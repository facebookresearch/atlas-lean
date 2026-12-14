/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
public import Mathlib.Analysis.Matrix.Normed
import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonal
import Mathlib.Tactic.Positivity

/-! # Frobenius normalization of the cubic polar iteration

The proof of `polarNewtonSchulz_normalized` derives the normalized limit from the
Frobenius norm identity, positive rescaling, and cubic convergence on $(0,\sqrt 3)$.

## References

- [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
  (§1.2, (2))][amsel2026polarExpress].
- [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
  (Appendix A, (36))][bernstein2024oldOptimizer].
-/

@[expose] public section

namespace Matrix

open Filter Set
open scoped Topology Matrix.Norms.Frobenius

variable {m n r : ℕ}

/-- A rectangular factorization in orthonormal column frames has squared
Frobenius norm equal to the sum of the squared diagonal entries. The
entries can be signed, and the empty diagonal has squared norm zero.

Derived here from the Frobenius trace formula and cyclicity of trace.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(§1, notation for the Frobenius norm and rank-reduced SVD)][amsel2026polarExpress]. -/
theorem frobenius_sq_of_orthonormal_factors
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * diagonal d * Vᵀ‖ ^ (2 : ℕ) = ∑ i, d i ^ (2 : ℕ) := by
  rw [frobenius_sq_eq_trace, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose]
  have hgram : V * (diagonal d * Uᵀ) * (U * diagonal d * Vᵀ) =
      V * diagonal (fun i => d i ^ (2 : ℕ)) * Vᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
    rw [← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
    simp only [pow_two]
  rw [hgram, trace_mul_comm (V * diagonal _), ← Matrix.mul_assoc, hV,
    Matrix.one_mul, trace_diagonal]

/-- Dividing a nonzero matrix by its Frobenius norm puts every positive singular value in
$(0,1]$ and preserves its canonical polar factor. The cubic Newton–Schulz iteration started
from this normalized matrix converges to the original canonical factor. This follows from
the singular-value reduction in *The Polar Express*, arXiv:2505.16932v5, §2, together with
the Frobenius bound on each singular value. -/
theorem polarNewtonSchulz_normalized (G : Matrix (Fin m) (Fin n) ℝ) (hG₀ : G ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hG : G = U * diagonal s * Vᵀ)
    (hs : ∀ i, 0 < s i) :
    let X : Matrix (Fin m) (Fin n) ℝ := ‖G‖⁻¹ • G
    (∀ i, s i / ‖G‖ ∈ Ioc 0 1) ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor) := by
  dsimp only
  have hN : 0 < ‖G‖ := norm_pos_iff.mpr hG₀
  have hsq : ‖G‖ ^ (2 : ℕ) = ∑ i, s i ^ (2 : ℕ) :=
    hG ▸ frobenius_sq_of_orthonormal_factors U V s hU hV
  have hpos (i : Fin r) : s i / ‖G‖ ∈ Ioc 0 1 := by
    refine ⟨div_pos (hs i) hN, (div_le_one hN).mpr ?_⟩
    have hi : s i ^ (2 : ℕ) ≤ ‖G‖ ^ (2 : ℕ) := by
      rw [hsq]
      exact Finset.single_le_sum (f := fun j => s j ^ (2 : ℕ))
        (fun j _ => sq_nonneg (s j)) (Finset.mem_univ i)
    nlinarith [hs i, norm_nonneg G]
  let X : Matrix (Fin m) (Fin n) ℝ := ‖G‖⁻¹ • G
  let d : Fin r → ℝ := fun i => s i / ‖G‖
  have hd : d = ‖G‖⁻¹ • s := by funext i; simp [d, div_eq_mul_inv, mul_comm]
  have hX : X = U * diagonal d * Vᵀ := by
    rw [hd, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (‖G‖⁻¹ • ·) hG
  have hP : X.polarFactor = G.polarFactor := by
    rw [hX, hG, polarFactor_compact_svd U V d hU hV (fun i => (hpos i).1),
      polarFactor_compact_svd U V s hU hV hs]
  have h3 : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  refine ⟨hpos, hP, ?_⟩
  rw [← hP]
  exact tendsto_polarNewtonSchulz_iterate_of_compact_svd X U V d hU hV hX
    (fun i => ⟨(hpos i).1, (hpos i).2.trans_lt h3⟩)

end Matrix
