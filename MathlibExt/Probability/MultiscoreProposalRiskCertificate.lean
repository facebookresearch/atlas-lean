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
# Common proposals for several oracle totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34 and Algorithm
2.35, pp. 29–30. Vadhan estimates one oracle average and samples tagged occurrences for DNF
counting. The common-proposal worst-second-moment certificate for multiple score functions is
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MultiscoreProposalRiskCertificate
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Importance-score second moment.** Estimate a discrete total by sampling a point
from proposal $p$ and weighting the selected summand by $1/p_i$. For positive probabilities
its raw second moment is the following sum. The objective here compares raw second moments,
not variances for totals with different means.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34 and Algorithm
2.35, pp. 29–30. The source uses random proposals in approximate counting. Here several oracle
totals must share one proposal law. -/
noncomputable def second (f p : I → ℝ) := ∑ i,(f i)^2/p i

/-- **Squared excess of a common proposal.** Suppose the nonnegative score multipliers
sum to one and a positive normalized design $p$ satisfies $\sum_j\lambda_j f_{ji}^2=Cp_i^2$
for every point $i$. This is the square-root balancing rule with positive normalizer $C$.
For any positive normalized rival, the weighted second moment exceeds $C$ by an explicit
weighted squared displacement of the proposal. If no score at the design exceeds $C$, then
every rival has some score whose second moment is at least $C$; matching the threshold for
all scores forces the proposal itself to coincide with $p$. This is a certificate for a
given choice of multipliers, not a claim that every data set has a positive optimizer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34 and Algorithm
2.35, pp. 29–30. Vadhan samples tagged satisfying assignments to count one union. The
multiple-score balance certificate and the exact equality case are derived here. -/
theorem certificate (f : J → I → ℝ) (weights : J → ℝ) (p : I → ℝ) (C : ℝ) (pos : 0 < C)
    (lp : ∀ j, 0 ≤ weights j) (ls : ∑ j, weights j = 1) (pp : ∀ i, 0 < p i) (ps : ∑ i, p i = 1)
    (balance : ∀ i, (∑ j, weights j * (f j i) ^ 2) = C * (p i) ^ 2) :
    (∀ q : I → ℝ,(∀ i,0 < q i) → (∑ i,q i)=1 →
      (∑ j,weights j*second (f j) q)-C=C*∑ i,(p i-q i)^2/q i) ∧
      ((∀ j,second (f j) p ≤ C) → ∀ q : I → ℝ,(∀ i,0 < q i) → (∑ i,q i)=1 →
        (∃ j,C ≤ second (f j) q) ∧ ((∀ j,second (f j) q ≤ C) ↔ q=p)) := by
  have gap (q : I → ℝ) (qp : ∀ i,0 < q i) (qs : (∑ i,q i)=1) :
      (∑ j,weights j*second (f j) q)-C=C*∑ i,(p i-q i)^2/q i := by
    have weighted : (∑ j,weights j*second (f j) q)=C*∑ i,(p i)^2/q i := by
      unfold second; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
      simp_rw [← mul_div_assoc,← sum_div,balance]
    have term i : (p i)^2/q i=(p i-q i)^2/q i+2*p i-q i := by field_simp [(qp i).ne']; ring
    rw [weighted]; simp_rw [term,sum_sub_distrib,sum_add_distrib,← mul_sum,ps,qs]; ring
  refine ⟨gap,?_⟩; intro attained q qp qs
  have nn i := div_nonneg (sq_nonneg (p i-q i)) (qp i).le
  have diff := gap q qp qs; have n := sum_nonneg (s := univ) fun i _ ↦ nn i
  have avg : C ≤ ∑ j,weights j*second (f j) q := by nlinarith [mul_nonneg pos.le n]
  have any : ∃ j,0<weights j := by
    by_contra! h
    have z : (∑ j,weights j)=0 := sum_eq_zero fun j _ ↦ le_antisymm (h j) (lp j)
    linarith
  constructor
  · by_contra! all; obtain ⟨j,hj⟩ := any
    have strict : (∑ j,weights j*second (f j) q)<∑ j,weights j*C :=
      sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (all i).le (lp i))
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left (all j) hj⟩
    rw [← sum_mul,ls,one_mul] at strict; linarith
  · constructor
    · intro all; have le : (∑ j,weights j*second (f j) q) ≤ ∑ j,weights j*C :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (all j) (lp j)
      rw [← sum_mul,ls,one_mul] at le
      have zero : (∑ i,(p i-q i)^2/q i)=0 := by
        apply (mul_eq_zero.mp (show C*(∑ i,(p i-q i)^2/q i)=0 by linarith)).resolve_left pos.ne'
      funext i; have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i)).mp zero i (mem_univ _)
      have e := (div_eq_zero_iff.mp z).resolve_right (qp i).ne'; nlinarith [sq_nonneg (p i-q i)]
    · rintro rfl; exact attained

end MathlibExt.Probability.MultiscoreProposalRiskCertificate
