/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace WeakH1CalderonLogStability3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

/-- Weak `H¹(Q_L) → H¹(Q_L)*` Dirichlet-to-Neumann operator-norm discrepancy bound `‖Λ_{γ₁} - Λ_{γ₂}‖ ≤ δ`. -/
def HasWeakH1DtNBound (L : ℝ) (A₁ A₂ : AnisoMatR 3) (δ : ℝ) : Prop :=
  ∀ (G H U₁ U₂ : H1Ambient L), G ∈ H1Box3 L → H ∈ H1Box3 L →
    IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
    IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
    |h1AnisoBilin L A₁ U₁ H - h1AnisoBilin L A₂ U₂ H| ≤ δ * ‖G‖ * ‖H‖

/-- Real-conductivity Liouville potential `q_γ = Δ(√γ) / √γ`. -/
noncomputable def liouvillePotentialReal (γ : R3 → ℝ) (x : R3) : ℂ :=
  Laplacian.laplacian (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) x / ((Real.sqrt (γ x) : ℝ) : ℂ)

/-- Explicit stability constant for the `C²` weak `H¹(Q_L)` 3D Calderón log-stability theorem. -/
noncomputable def weakH1CalderonConstC2 (L c_min C_max M₁ M₀ : ℝ) : ℝ :=
  let A_exp := 3 * L + 2
  let K_γ := 3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3)
  let C_W := K_γ * 2 * (10 * (L ^ 3 + 8 * L ^ 3) + 8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (2 * M₀) ^ 2)
  let C_F := 4 * C_W + 56 * L ^ 4 * M₀ ^ 2 / Real.pi
  let K_w := Real.sqrt (2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2)
  let K_low := C_max * L / (Real.sqrt 12 * Real.pi ^ (3 / 2 : ℝ))
  let C_main := (2 * C_max * L / (Real.sqrt 12 * c_min)) *
    (K_low * C_F + K_w * (2 * M₀ * Real.sqrt (L ^ 3))) * (2 * A_exp) ^ (2 / 5 : ℝ)
  let s_min := max 1 (4 * L * M₀ / Real.pi)
  let C_triv := C_max * Real.sqrt (L ^ 3) * (2 * A_exp * s_min) ^ (2 / 5 : ℝ)
  max C_main C_triv

/-- Explicit stability constant for the rough `C^{1,1}` weak `H¹(Q_L)` 3D Calderón log-stability theorem. -/
noncomputable def weakH1CalderonConstC11 (L c_min C_max M₁ L₁ : ℝ) : ℝ :=
  let M₀_11 := 3 * ((35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2))
  let C_pert := 1 + 2 * Real.sqrt 3 * M₁ * (C_max / c_min) ^ 2
  let C_2 := weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11
  let C_main := 2 ^ (2 / 5 : ℝ) * C_2 + 2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3)
  let C_triv := C_max * Real.sqrt (L ^ 3) *
    (max 1 (2 * Real.log (C_pert * Real.exp 1))) ^ (2 / 5 : ℝ)
  max C_main C_triv

/-- Explicit rough `C^{1,1} \ C²` radial bump conductivity witness `γ(x) = 1 + ½ max(0, 1 - ‖x‖² / R₀²)²`. -/
noncomputable def c11RadialBumpCond (R₀ : ℝ) (x : R3) : ℝ :=
  1 + (1 / 2 : ℝ) * (max 0 (1 - ‖x‖ ^ 2 / R₀ ^ 2)) ^ 2

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma hasWeakH1DtNBound_to_ext {L c_min C_max δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_c : Continuous γ₁) (hγ₂_c : Continuous γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (h : HasWeakH1DtNBound L (isoMat3 γ₁) (isoMat3 γ₂) δ) :
    MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.HasWeakH1DtNBound
      hL hc_min hγ₁_c hγ₂_c hγ₁_bd hγ₂_bd δ := by
  intro g h'
  have hA₁ := MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.isoMat_cont hγ₁_c
  have hE₁ := MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.isAnisoElliptic_isoMat hγ₁_bd
  have hA₂ := MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.isoMat_cont hγ₂_c
  have hE₂ := MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.isAnisoElliptic_isoMat hγ₂_bd
  let u₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ g
  let u₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
  have hu₁ : IsWeakH1AnisoHarmonic L (isoMat3 γ₁) u₁.1 :=
    (isWeakH1AnisoHarmonic_iff hL (isoMat3 γ₁) u₁.1).mpr
      ⟨u₁.2, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic
        hL hc_min hA₁ hE₁ g⟩
  have hu₂ : IsWeakH1AnisoHarmonic L (isoMat3 γ₂) u₂.1 :=
    (isWeakH1AnisoHarmonic_iff hL (isoMat3 γ₂) u₂.1).mpr
      ⟨u₂.2, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic
        hL hc_min hA₂ hE₂ g⟩
  have hsub₁ : u₁.1 - g.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL (u₁.1 - g.1)).mpr
      ⟨(u₁ - g).2, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem
        hL hc_min hA₁ hE₁ g⟩
  have hsub₂ : u₂.1 - g.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL (u₂.1 - g.1)).mpr
      ⟨(u₂ - g).2, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem
        hL hc_min hA₂ hE₂ g⟩
  exact h g.1 h'.1 u₁.1 u₂.1 ((mem_H1Box3_iff L g.1).mpr g.2) ((mem_H1Box3_iff L h'.1).mpr h'.2)
    hu₁ hsub₁ hu₂ hsub₂

end H1Bridge

theorem weakH1_calderon_c2_log_stability_3d {L c_min C_max M₁ M₀ δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hq₁_bd : ∀ x ∈ boxSetND b3 L, ‖liouvillePotentialReal γ₁ x‖ ≤ M₀)
    (hq₂_bd : ∀ x ∈ boxSetND b3 L, ‖liouvillePotentialReal γ₂ x‖ ≤ M₀)
    (hout : ∀ x : R3, x ∉ boxSetND b3 L → γ₁ x = γ₂ x)
    (hdtn : HasWeakH1DtNBound L (isoMat3 γ₁) (isoMat3 γ₂) δ) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      weakH1CalderonConstC2 L c_min C_max M₁ M₀ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) :=
  MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.weakH1_calderon_C2_log_stability_3D
    hL hc_min hM₁ hM₀ hδ0 hδ1 hγ₁ hγ₂ hγ₁_bd hγ₂_bd hγ₁_grad hγ₂_grad hq₁_bd hq₂_bd hout
    (hasWeakH1DtNBound_to_ext hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd hdtn)

theorem weakH1_calderon_rough_c11_log_stability_3d {L R₀ γ₀ c_min C_max M₁ L₁ δ : ℝ}
    (hL : 0 < L) (hR₀ : R₀ < L / 2) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hγ₁_lip : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₂_lip : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₁_out : ∀ x : R3, x ∉ closedBall (0 : R3) R₀ → γ₁ x = γ₀)
    (hγ₂_out : ∀ x : R3, x ∉ closedBall (0 : R3) R₀ → γ₂ x = γ₀)
    (hdtn : HasWeakH1DtNBound L (isoMat3 γ₁) (isoMat3 γ₂) δ) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      weakH1CalderonConstC11 L c_min C_max M₁ L₁ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) :=
  MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.weakH1_calderon_rough_C11_log_stability_3D
    hL hR₀ hc_min hM₁ hL₁ hδ0 hδ1 hγ₁ hγ₂ hγ₁_bd hγ₂_bd hγ₁_grad hγ₂_grad hγ₁_lip hγ₂_lip
    hγ₁_out hγ₂_out
    (hasWeakH1DtNBound_to_ext hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd hdtn)

theorem weakH1_calderon_rough_c11_uniqueness_3d {L R₀ γ₀ c_min C_max M₁ L₁ : ℝ}
    (hL : 0 < L) (hR₀ : R₀ < L / 2) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hγ₁_lip : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₂_lip : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₁_out : ∀ x : R3, x ∉ closedBall (0 : R3) R₀ → γ₁ x = γ₀)
    (hγ₂_out : ∀ x : R3, x ∉ closedBall (0 : R3) R₀ → γ₂ x = γ₀)
    (heq : HasWeakH1DtNBound L (isoMat3 γ₁) (isoMat3 γ₂) 0) :
    ∀ x : R3, γ₁ x = γ₂ x :=
  MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.weakH1_calderon_rough_C11_uniqueness_3D
    hL hR₀ hc_min hM₁ hL₁ hγ₁ hγ₂ hγ₁_bd hγ₂_bd hγ₁_grad hγ₂_grad hγ₁_lip hγ₂_lip
    hγ₁_out hγ₂_out fun g h' => by
      have h0 := hasWeakH1DtNBound_to_ext hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd heq g h'
      simp only [zero_mul] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

theorem c11_radial_bump_non_c2_witness {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ContDiff ℝ 1 (c11RadialBumpCond R₀) ∧
    (∀ x : R3, (1 : ℝ) ≤ c11RadialBumpCond R₀ x ∧ c11RadialBumpCond R₀ x ≤ 3 / 2) ∧
    (∀ x : R3, x ∉ closedBall (0 : R3) R₀ → c11RadialBumpCond R₀ x = 1) ∧
    (∀ x : R3, ‖fderiv ℝ (c11RadialBumpCond R₀) x‖ ≤ 2 / R₀) ∧
    (∀ x y : R3, ‖fderiv ℝ (c11RadialBumpCond R₀) x - fderiv ℝ (c11RadialBumpCond R₀) y‖ ≤
      (6 / R₀ ^ 2) * ‖x - y‖) ∧
    ¬ ContDiff ℝ 2 (c11RadialBumpCond R₀) :=
  MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D.c11RadialBumpCond_props_and_not_C2 hR₀

end WeakH1CalderonLogStability3DChallenge
end
