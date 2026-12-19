/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Budgeted inclusion sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28 and its proof, pp. 68–69; Definition 3.29, p. 71. Vadhan uses pairwise
independence for an average and defines averaging samplers. The unequal-probability estimator,
worst-case risk and capped optimal allocation here are local.
-/

@[expose] public section
namespace MathlibExt.Probability.InclusionBudgetAllocation
open Finset
variable {I R : Type*} [Fintype I] [Fintype R]

/-- **Inverse-probability total.** For one realized sample, multiply every coordinate value
by its inclusion indicator and divide by its individual inclusion probability. Add across the
finite population to estimate its total, not its mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28 and its proof, pp. 68–69; Definition 3.29, p. 71. Vadhan studies
averages from pairwise independent draws. The estimator here allows arbitrary positive inclusion
rates. -/
noncomputable def estimate (z : R → I → ℝ) (q x : I → ℝ) (r : R) := ∑ i, z r i*(x i/q i)

/-- **Risk functional.** For positive coordinate inclusion probabilities in a finite
population, each squared value contributes its square times the inverse rate minus one.
This describes sampling without repeated selections at an individual coordinate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28 and its proof, pp. 68–69; Definition 3.29, p. 71. The source uses
pairwise independence to remove covariance terms. This unequal-rate risk formula is local. -/
noncomputable def risk (x q : I → ℝ) := ∑ i, (x i)^2*((q i)⁻¹-1)

/-- **Exact expectation and risk from inclusion moments.** For a finite seed law and finite
population with positive inclusion rates, assume the weighted first moments equal those rates,
the diagonal second moments equal the first, and distinct-coordinate second moments factor.
Then the estimate is unbiased and its mean squared deviation is the risk functional. These
moment identities cover pairwise independent Bernoulli inclusions; mutual independence is
unnecessary. Algebraically only normalization of the real seed weights is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28 and its proof, pp. 68–69; Definition 3.29, p. 71. The proof of
Proposition 3.28 cancels off-diagonal covariances. The inverse-inclusion total and exact variance
here are derived separately. -/
theorem exact_risk (p : R → ℝ) (h1 : ∑ r, p r = 1) (z : R → I → ℝ) (q x : I → ℝ)
    (hq : ∀ i, 0 < q i) (mean : ∀ i, (∑ r, p r * z r i) = q i)
    (diag : ∀ i, (∑ r, p r * z r i * z r i) = q i)
    (pair : ∀ i j, i ≠ j → (∑ r, p r * z r i * z r j) = q i * q j) :
    (∑ r, p r*estimate z q x r) = ∑ i, x i ∧
    (∑ r, p r*(estimate z q x r-∑ i, x i)^2) = risk x q := by
  classical
  let f := fun r i ↦ (z r i-q i)*(x i/q i)
  have center r : estimate z q x r-∑ i, x i = ∑ i, f r i := by
    unfold estimate; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    dsimp [f]; field_simp [(hq i).ne']
  have cov i j : (∑ r, p r*((z r i-q i)*(z r j-q j))) = if i=j then q i-(q i)^2 else 0 := by
    have e r : p r*((z r i-q i)*(z r j-q j)) = p r * z r i * z r j - (p r * z r i)*q j -
        (p r*z r j)*q i + p r*(q i*q j) := by ring
    simp_rw [e]; rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
      mean,mean,h1]; by_cases h : i=j
    · subst j; rw [diag]; simp; ring
    · rw [pair _ _ h]; simp [h]; ring
  constructor
  · unfold estimate; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    simp_rw [← mul_assoc,← sum_mul,mean]; field_simp [(hq i).ne']
  · simp_rw [center,pow_two,sum_mul_sum,mul_sum]; rw [sum_comm]; apply Eq.trans
      (sum_congr rfl (fun i _ ↦ sum_comm (s := (univ : Finset R)) (t := (univ : Finset I))))
    unfold risk; apply sum_congr rfl; intro i _
    have e j r : p r*(f r i*f r j) = (p r*((z r i-q i)*(z r j-q j)))*((x i/q i)*(x j/q j)) := by
      dsimp [f]; ring
    simp_rw [e,← sum_mul,cov]; simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    field_simp [(hq i).ne']

/-- **Optimal capped allocation and a quantitative gap.** Give each finite coordinate a
strictly positive envelope and choose a positive scale. Include coordinate $i$ with probability
$\min(1,a_i/t)$ and set the budget to the sum of those probabilities. Against every positive
allocation at most one with the same total, the worst-case risk for values bounded by the
envelopes is smaller by at least a weighted squared distance between allocations. Equality
forces the same allocation. This is a budget parametrized by scale, not a claim that a given
scale uses the entire population.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28 and its proof, pp. 68–69; Definition 3.29, p. 71. The source's
equal-weight averaging sampler is only context. The clipped inverse-probability allocation and
strict gap are derived here. -/
theorem allocation (a q : I → ℝ) (t : ℝ) (ht : 0 < t) (ha : ∀ i, 0 < a i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) :
    let s := fun i ↦ min 1 (a i/t)
    (∑ i, q i) = ∑ i, s i →
    (∀ x : I → ℝ, (∀ i, |x i| ≤ a i) → risk x q ≤ risk a q) ∧
    (risk a s + ∑ i, (a i/s i)^2*(q i-s i)^2/q i ≤ risk a q) ∧
    (risk a s = risk a q ↔ q=s) := by
  intro s sumq
  have pos i : 0 < s i := lt_min zero_lt_one (div_pos (ha i) ht)
  have term i : (a i)^2*((s i)⁻¹-1) + (a i/s i)^2*(q i-s i)^2/q i + t^2*(s i-q i) ≤
      (a i)^2*((q i)⁻¹-1) := by
    have id : (a i)^2*((q i)⁻¹-1) - (a i)^2*((s i)⁻¹-1) =
        (a i/s i)^2*(q i-s i)^2/q i + (a i/s i)^2*(s i-q i) := by
      field_simp [(hq i).1.ne',(pos i).ne']; ring
    have lk : t^2*(s i-q i) ≤ (a i/s i)^2*(s i-q i) := by
      by_cases h : 1 ≤ a i/t
      · have e : s i=1 := min_eq_left h; rw [e,div_one]
        have k := (le_div_iff₀ ht).mp h
        exact mul_le_mul_of_nonneg_right (by nlinarith [ha i]) (by linarith [(hq i).2])
      · have e : s i=a i/t := min_eq_right (le_of_not_ge h); rw [e]
        have z : a i/(a i/t) = t := by field_simp [(ha i).ne']
        rw [z]
    linarith
  have gap := sum_le_sum (s := univ) (fun i _ ↦ term i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sumq,sub_self,mul_zero,add_zero] at gap
  refine ⟨?_,gap,?_⟩
  · intro x hx; apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_right
    · exact (sq_le_sq).mpr (by simpa [(abs_of_pos (ha i))] using hx i)
    · exact sub_nonneg.mpr ((one_le_inv₀ (hq i).1).mpr (hq i).2)
  · constructor
    · intro eq; have nn i : 0 ≤ (a i/s i)^2*(q i-s i)^2/q i := by
        have h := (hq i).1; positivity
      have zero : ∑ i, (a i/s i)^2*(q i-s i)^2/q i = 0 := by
        change risk a s + _ ≤ risk a q at gap
        have b := sum_nonneg (s := univ) fun i _ ↦ nn i; linarith
      funext i; have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn j)).mp zero i (mem_univ i)
      have nz := (div_pos (ha i) (pos i)).ne'; field_simp [(hq i).1.ne'] at z; grind
    · rintro rfl; rfl

end MathlibExt.Probability.InclusionBudgetAllocation
