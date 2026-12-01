/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.SparseRecoveryRIP
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Noiseless sparse recovery in the Euclidean norm

For `s ≥ 1`, if a real sensing matrix has the restricted isometry property of order `2 s`
with constant `δ < √2 - 1`, the Euclidean error of any exact-feasible `ℓ₁` minimizer is bounded
by the omitted `ℓ₁` mass on the complement of any set of at most `s` indices, multiplied by
`2 (1 + ρ) / ((1 - ρ) √s)`, where `ρ = √2 δ / (1 - δ)`.

## References

* Emmanuel J. Candès, *The restricted isometry property and its implications for compressed
  sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008), 589–592, Theorem 1.2, equation (5) (p. 590).
  Section 2 (p. 591) obtains (5) by taking zero noise in Theorem 1.3, equation (8).
* Emmanuel J. Candès, Justin K. Romberg, and Terence Tao, *Stable Signal Recovery from Incomplete
  and Inaccurate Measurements*, Comm. Pure Appl. Math. 59 (2006), 1207–1223, Section 2.
  Candès (2008), Section 2, credits this argument as the basis of the recovery proofs.
* `MathlibExt.Analysis.Approximation.SparseRecoveryRIP` supplies
  `sqrt_sum_sq_sub_le_of_hasRIP_of_noisy`, the formalization of the noisy bound used here.
-/

public section

open Finset Matrix MathlibExt.Analysis.Approximation.SparseRestrictedIsometry

namespace MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted

/-- **Noiseless recovery, `ℓ₂` error** (E. J. Candès, *The restricted isometry property and its
implications for compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592,
Theorem 1.2, eq. (5)): let `s ≥ 1` and let `Φ` have the restricted isometry property of order
`2 s` with a constant `δ < √2 - 1`. Let `xhat` be a solution of `min ‖x̃‖₁` subject to
`Φ x̃ = Φ x`. Then `‖xhat - x‖₂ ≤ C₀ s^{-1/2} ‖x - x_s‖₁` with `C₀ = 2 (1 + ρ) / (1 - ρ)` and
`ρ = √2 δ / (1 - δ)`; here `‖x - x_s‖₁` is replaced by `∑_{j ∉ S} |x j|` for an arbitrary set
`S` of at most `s` indices, an equivalent formulation since `x_s` is the best `s`-term
approximation of `x`. -/
theorem sqrt_sum_sq_sub_le_of_hasRIP {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hΦ : HasRIP Φ (2 * s) δ)
    (hδ : δ < √2 - 1) {x xhat : ι → ℝ} (hfeas : Φ *ᵥ xhat = Φ *ᵥ x)
    (hmin : ∀ w : ι → ℝ, Φ *ᵥ w = Φ *ᵥ x → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    {S : Finset ι} (hS : #S ≤ s) :
    √(∑ j, (xhat j - x j) ^ 2) ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) / √s * ∑ j ∈ Sᶜ, |x j| := by
  have hy : Φ *ᵥ x = Φ *ᵥ x + (0 : Fin m → ℝ) := (add_zero _).symm
  have hfeas' : √(∑ i, (Φ *ᵥ x - Φ *ᵥ xhat) i ^ 2) ≤ 0 := by simp [hfeas]
  have hmin' (w : ι → ℝ) (hw : √(∑ i, (Φ *ᵥ x - Φ *ᵥ w) i ^ 2) ≤ 0) :
      ∑ j, |xhat j| ≤ ∑ j, |w j| := by
    have hsq : (∑ i, (Φ *ᵥ x - Φ *ᵥ w) i ^ 2) ≤ 0 := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (Real.sqrt_le_left (le_refl (0 : ℝ))).mp hw
    have hsum := hsq.antisymm (sum_nonneg fun _ _ => sq_nonneg _)
    apply hmin w
    funext i
    exact (sub_eq_zero.mp ((sum_sq_eq_zero_iff univ _).mp hsum i (mem_univ i))).symm
  simpa only [mul_zero, add_zero] using
    sqrt_sum_sq_sub_le_of_hasRIP_of_noisy hs hΦ hδ hy (by simp) hfeas' hmin' hS

end MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted
