# Unconditional Weak `H¹(Q_L)` 3D Calderón Explicit Log-Stability for `C²` and Rough `C^{1,1}` Conductivities (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **unconditional, end-to-end weak `H¹(Q_L)` 3D Calderón single-logarithmic stability `O((log(1/δ))^{-2/5})`** (adapting Alessandrini 1988, *Applicable Analysis* 27, `doi:10.1080/00036818808839730`), with zero black-box assumptions, zero assumed `C²` Dirichlet lifts, and zero `H^α` assumptions on the Liouville potential:

1. **`weakH1_calderon_c2_log_stability_3d`** — Explicit `O((log(1/δ))^{-2/5})` stability for `C²` conductivities from weak `H¹(Q_L) → H¹(Q_L)*` DtN data.
2. **`weakH1_calderon_rough_c11_log_stability_3d`** — Explicit `O((log(1/δ))^{-2/5})` stability for genuinely rough `C^{1,1}` conductivities (only `ContDiff ℝ 1` with Lipschitz gradient).
3. **`weakH1_calderon_rough_c11_uniqueness_3d`** — Exact weak `H¹(Q_L)` uniqueness corollary for rough `C^{1,1}` conductivities.
4. **`c11_radial_bump_non_c2_witness`** — Concrete `C^{1,1} \ C²` radial bump conductivity `1 + ½ max(0, 1 - ‖x‖²/R₀²)²` satisfying every hypothesis while proving `¬ ContDiff ℝ 2`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
