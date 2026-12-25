/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Unconditional Weak `H¹(Q_L)` 3D Calderón Explicit Log-Stability for `C²` and Rough `C^(1, 1)` Conductivities
-/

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

/-- **Unconditional End-to-End Weak `H¹(Q_L)` 3D Calderón Explicit Log-Stability (`C²` Conductivities):**
for `C²` conductivities `γ₁, γ₂` bounded in `[c_min, C_max]` with `‖∇γᵢ‖ ≤ M₁`, `‖q_{γᵢ}‖ ≤ M₀` on `Q_L`,
agreeing outside `Q_L`, and any `0 < δ ≤ e⁻¹`, a weak `H¹(Q_L) → H¹(Q_L)*` DtN discrepancy `≤ δ` yields
`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ weakH1CalderonConstC2 L c_min C_max M₁ M₀ · (log(1/δ))^{-2/5}` (zero black boxes,
zero assumed `C²` Dirichlet lifts, zero `H^α` regularity on `q_γ`). -/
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
      weakH1CalderonConstC2 L c_min C_max M₁ M₀ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
  sorry

/-- **Unconditional End-to-End Weak `H¹(Q_L)` 3D Calderón Explicit Log-Stability (Rough `C^{1,1}` Conductivities):**
for genuinely rough `C^{1,1}` conductivities (`ContDiff ℝ 1` with `L₁`-Lipschitz gradient, NOT assumed `C²`!)
equal to background constant `γ₀` outside `closedBall 0 R₀` (`R₀ < L / 2`), and any `0 < δ ≤ e⁻¹`, a weak
`H¹(Q_L) → H¹(Q_L)*` DtN discrepancy `≤ δ` yields
`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ weakH1CalderonConstC11 L c_min C_max M₁ L₁ · (log(1/δ))^{-2/5}`. -/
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
      weakH1CalderonConstC11 L c_min C_max M₁ L₁ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
  sorry

/-- **Exact Uniqueness Corollary for Rough `C^{1,1}` Conductivities from Weak `H¹(Q_L)` DtN Data:**
equal weak `H¹(Q_L)` DtN pairings (`δ = 0`) imply `γ₁ = γ₂` everywhere on `ℝ³`. -/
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
    ∀ x : R3, γ₁ x = γ₂ x := by
  sorry

/-- **Non-Vacuousness Witness (`C^{1,1} \ C²`):** `c11RadialBumpCond R₀` satisfies EVERY hypothesis of the
rough `C^{1,1}` stability and uniqueness theorems while being strictly non-`C²` (`¬ ContDiff ℝ 2`). -/
theorem c11_radial_bump_non_c2_witness {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ContDiff ℝ 1 (c11RadialBumpCond R₀) ∧
    (∀ x : R3, (1 : ℝ) ≤ c11RadialBumpCond R₀ x ∧ c11RadialBumpCond R₀ x ≤ 3 / 2) ∧
    (∀ x : R3, x ∉ closedBall (0 : R3) R₀ → c11RadialBumpCond R₀ x = 1) ∧
    (∀ x : R3, ‖fderiv ℝ (c11RadialBumpCond R₀) x‖ ≤ 2 / R₀) ∧
    (∀ x y : R3, ‖fderiv ℝ (c11RadialBumpCond R₀) x - fderiv ℝ (c11RadialBumpCond R₀) y‖ ≤
      (6 / R₀ ^ 2) * ‖x - y‖) ∧
    ¬ ContDiff ℝ 2 (c11RadialBumpCond R₀) := by
  sorry

end WeakH1CalderonLogStability3DChallenge
end
