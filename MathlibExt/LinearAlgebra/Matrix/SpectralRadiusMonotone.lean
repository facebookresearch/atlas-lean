/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Monotonicity of the spectral radius on nonnegative matrices

For real square matrices of the same finite size with $0 \le A \le B$ entrywise, all natural
powers preserve the comparison. The induced infinity norm of each power of the complexification
of $A$ is then bounded by that of the corresponding power of $B$. Gelfand's formula gives the
spectral radius comparison.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10,
  Proposition 1.26, Corollary 1.27 and Theorem 1.28 (pp. 28–29). The proof uses the induced
  infinity norm in place of the induced one-norm.
  <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
-/

public section

open scoped Matrix.Norms.Operator NNReal ENNReal

namespace Matrix

/-- **Monotonicity of powers and spectral radius on nonnegative matrices.** Let $A$ and $B$ be
real square matrices indexed by the same finite type, with $0 \le A \le B$ entrywise. Then
$A^k \le B^k$ entrywise for every natural $k$, including $k=0$, and $\rho(A) \le \rho(B)$.
The radii are those of the complexified matrices, taken in $[0,+\infty]$ with empty supremum
$0$. The empty index type is allowed: the entrywise comparisons are vacuous and both radii are
$0$.

See Yousef Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §1.10,
Corollary 1.27 and Theorem 1.28. -/
theorem powers_le_and_spectralRadius_le_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    (∀ (k : ℕ) i j, (A ^ k) i j ≤ (B ^ k) i j) ∧
      spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) := by
  have hB i j := (hA i j).trans (hAB i j)
  have hpow (k : ℕ) : ∀ i j, (A ^ k) i j ≤ (B ^ k) i j := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i j
      simp only [pow_succ', Matrix.mul_apply]
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul (hAB i l) (ih l j) (pow_apply_nonneg hA k l j) (hB i l)
  refine ⟨hpow, ?_⟩
  let f := (algebraMap ℝ ℂ).mapMatrix (m := n)
  change spectralRadius ℂ (f A) ≤ spectralRadius ℂ (f B)
  refine le_of_tendsto_of_tendsto'
    (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (f A))
    (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (f B)) ?_
  intro k
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr (Nat.cast_nonneg k))
  rw [ENNReal.coe_le_coe, ← map_pow, ← map_pow, linfty_opNNNorm_def, linfty_opNNNorm_def]
  refine Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  change ‖((A ^ k) i j : ℂ)‖ ≤ ‖((B ^ k) i j : ℂ)‖
  simpa only [Complex.norm_real, Real.norm_of_nonneg (pow_apply_nonneg hA k i j),
    Real.norm_of_nonneg (pow_apply_nonneg hB k i j)] using hpow k i j

end Matrix
