/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.ExponentialUpperBound
import MathlibExt.NumberTheory.GelfondSchneider

/-!
# The strict upper bound for the partition function

The non-strict estimate leaves only equality to exclude. For a positive rational $r$,
$\exp(\pi\sqrt r)$ is a value of $(-1)^{-i\sqrt r}$, hence is not an integer.

## References

* P. Erdős, *On an elementary proof of some asymptotic formulas in the theory of partitions*,
  Annals of Mathematics 43 (1942), equation (4), pp. 437–438.
-/

namespace Nat.Partition

private lemma exp_pi_mul_sqrt_ne_natCast {r : ℚ} (hr : 0 < r) (m : ℕ) :
    Real.exp (Real.pi * Real.sqrt (r : ℝ)) ≠ m := by
  let x := Real.sqrt (r : ℝ)
  have hx : 0 < x := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hx2 : (x : ℂ) ^ 2 = (r : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (r : ℝ) by exact_mod_cast hr.le)
  have ha : IsAlgebraic ℚ (-1 : ℂ) := by simpa using isAlgebraic_ratCast ℚ (-1 : ℚ)
  have hb_alg : IsAlgebraic ℚ (-(x : ℂ) * Complex.I) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [mul_pow, neg_sq, hx2, Complex.I_sq]
    simpa using isAlgebraic_ratCast ℚ (-r)
  have hb : -(x : ℂ) * Complex.I ∉ Set.range (algebraMap ℚ ℂ) := by
    rintro ⟨q, hq⟩
    have h := congrArg Complex.im hq
    simp at h
    linarith
  have ht := MathlibExt.NumberTheory.TranscendenceWanted.gelfondSchneider_complex_exp
    ha hb_alg (by norm_num) hb Complex.exp_pi_mul_I
  have he : -(x : ℂ) * Complex.I * (Real.pi * Complex.I) = ↑(Real.pi * x) := by
    push_cast
    linear_combination -(x : ℂ) * Real.pi * Complex.I_mul_I
  rw [he, ← Complex.ofReal_exp] at ht
  intro h
  have hm : (Real.exp (Real.pi * x) : ℂ) = (m : ℂ) := by exact_mod_cast h
  exact ht (hm ▸ isAlgebraic_natCast m)

/-- **Strict logarithmic bound for the partition function.** For a positive integer $n$, let
$p(n)$ count the integer partitions of $n$. Then $\log p(n)<\pi\sqrt{2n/3}$, where $\log$ is
the natural logarithm.

Source: P. Erdős, *On an elementary proof of some asymptotic formulas in the theory of partitions*,
equation (4), pp. 437–438 (1942), in logarithmic form. -/
public theorem log_card_lt_pi_mul_sqrt {n : ℕ} (hn : 0 < n) :
    Real.log (Fintype.card (Partition n)) < Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
  have hp : (0 : ℝ) < Fintype.card (Partition n) := by exact_mod_cast Fintype.card_pos
  rw [Real.log_lt_iff_lt_exp hp]
  apply lt_of_le_of_ne
  · rw [show 2 * (n : ℝ) / 3 = (2 / 3) * n by ring, Real.sqrt_mul (by norm_num), ← mul_assoc]
    exact card_le_exp n
  · simpa using (exp_pi_mul_sqrt_ne_natCast (r := 2 * n / 3) (by positivity) _).symm

end Nat.Partition
