/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Adjacent pairs for a scalar sampling design

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan samples to estimate an oracle average. This result chooses the pairing for a
different design with one fair selection per pair and an exact quadratic objective.
-/

@[expose] public section
namespace MathlibExt.Probability.AdjacentPairSamplingOptimum
open Finset
variable {E : Type*} [Fintype E]

/-- **Span of a pair of ranks.** For $g:\mathbb N\to\mathbb R$ and ranks $a,b$, the span is
$\sum_{a\le i<b} g(i)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. The source averages observations. Here the difference between the two alternatives in a
sampling stratum determines its quadratic risk. -/
noncomputable def span (g : ℕ → ℝ) (a b : ℕ) := ∑ i ∈ Ico a b,g i

/-- **Odd prefix cuts force the cost of adjacent pairs.** Pair up the $2n$ ranks, listing each pair
with its lower endpoint first. The sum of the squared spans is bounded below by the sum of squares
of gaps at ranks $0,2,\ldots,2n-2$, for nonnegative gaps. Indeed each even-index gap ends a prefix
of odd size, which no perfect pairing can match entirely internally. Gap nonnegativity lets the
square of each span pay for all such crossed gaps without double charging a squared span.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. The textbook studies directly sampled oracle means. The scalar matching lower bound here
determines the best paired sampling design for sorted values. -/
theorem optimum (n : ℕ) (l r : E → Fin (2 * n)) (ord : ∀ e, l e < r e) (g : ℕ → ℝ)
    (pos : ∀ i, 0 ≤ g i) (cover : ∀ k : Fin (2 * n),
      (∑ e,((if l e=k then 1 else 0)+(if r e=k then 1 else 0):ℕ))=1) :
    (∑ j ∈ range n,(g (2*j))^2) ≤ ∑ e,(span g (l e) (r e))^2 := by
  classical
  have cross (j : ℕ) (hj : j ∈ range n) : ∃ e,(l e).val ≤ 2*j ∧ 2*j < (r e).val := by
    let P := univ.filter (fun k : Fin (2 * n) ↦ k.val ≤ 2*j)
    have cp : P.card=2*j+1 := by
      have b : 2*j+1 ≤ 2*n := by have h := mem_range.mp hj; omega
      apply (card_bij (fun k _ ↦ k.val) (t := range (2*j+1)) ?_ ?_ ?_).trans (card_range _)
      · intro k hk; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
      · intro x _ y _ eq; exact Fin.ext eq
      · intro k hk; have h := mem_range.mp hk
        exact ⟨⟨k,by omega⟩,mem_filter.mpr ⟨mem_univ _,show k ≤ 2*j by omega⟩,rfl⟩
    by_contra no; push Not at no
    have eq (e : E) : l e ∈ P ↔ r e ∈ P := by
      simp only [P,mem_filter,mem_univ,true_and]; constructor
      · exact no e
      · intro h; exact (show (l e).val ≤ (r e).val from (ord e).le).trans h
    have same : (∑ k ∈ P, ∑ e, ((if l e=k then 1 else 0)+(if r e=k then 1 else 0):ℕ))=
        2*(∑ e,if r e ∈ P then 1 else 0) := by
      rw [sum_comm]; simp only [sum_add_distrib,sum_ite_eq,eq]; omega
    simp_rw [cover,sum_const,smul_eq_mul,mul_one,cp] at same; omega
  let cost := fun (e : E) j ↦ if (l e).val ≤ 2*j ∧ 2*j < (r e).val then (g (2*j))^2 else 0
  calc
    _ ≤ ∑ j ∈ range n,∑ e,cost e j := by
      apply sum_le_sum; intro j hj; obtain ⟨e,he⟩ := cross j hj
      have z : cost e j=(g (2*j))^2 := ite_eq_left he
      rw [← z]; exact single_le_sum (f := fun e ↦ cost e j)
        (fun e _ ↦ by dsimp [cost]; split_ifs <;> positivity) (mem_univ e)
    _ = ∑ e, ∑ j ∈ range n,cost e j := sum_comm
    _ ≤ _ := by
      apply sum_le_sum; intro e _
      let T := (range n).filter (fun j ↦ (l e).val ≤ 2*j ∧ 2*j < (r e).val)
      have sub : T.image (2*·) ⊆ Ico (l e).val (r e).val := by
        intro i hi; obtain ⟨j,h,rfl⟩ := mem_image.mp hi; exact mem_Ico.mpr (mem_filter.mp h).2
      dsimp only [cost]; rw [← sum_filter]
      calc _ = ∑ i ∈ T.image (2*·),(g i)^2 := (sum_image (fun i _ j _ h ↦ by omega)).symm
           _ ≤ ∑ i ∈ Ico (l e).val (r e).val,(g i)^2 :=
             sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ sq_nonneg _)
           _ ≤ _ := sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ pos i)

/-- **Consecutive pairs attain the bound of `optimum`.** For the pairs $(2j,2j+1)$ with $j<n$,
the sum of the squared spans equals $\sum_{j<n} g(2j)^2$. -/
theorem consecutive_attains (n : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ range n, (span g (2 * j) (2 * j + 1)) ^ 2 = ∑ j ∈ range n, (g (2 * j)) ^ 2 := by
  simp [span]

/-- **Weighted first and second moments of a signed sum.** Let $p:S\to\mathbb R$ and
$z:S\to E\to\mathbb R$ satisfy $\sum_s p(s)z(s,e)=0$ and
$\sum_s p(s)z(s,e)z(s,j)=[e=j]$ for all $e,j$. Then for every $d:E\to\mathbb R$, the weighted sum
of $\sum_e z(s,e)d(e)$ is $0$, and the weighted sum of its square is $\sum_e d(e)^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan uses pairwise independence in a variance bound. Here the exact variance connects
the matching objective to one-per-pair estimation. -/
theorem risk [DecidableEq E] {S : Type*} [Fintype S] (p : S → ℝ) (z : S → E → ℝ) (d : E → ℝ)
    (center : ∀ e, (∑ s, p s * z s e) = 0)
    (orth : ∀ e j, (∑ s, p s * (z s e * z s j)) = if e = j then 1 else 0)
    :
    (∑ s,p s*(∑ e,z s e*d e))=0 ∧ (∑ s,p s*(∑ e,z s e*d e)^2)=∑ e,(d e)^2 := by
  classical
  constructor
  · simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul,center,zero_mul,sum_const_zero]
  · simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro e _; rw [sum_comm]
    have term s j : p s*(z s e*d e*(z s j*d j))=(p s*(z s e*z s j))*(d e*d j) := by ring
    simp_rw [term,← sum_mul,orth]; simp [ite_mul]

end MathlibExt.Probability.AdjacentPairSamplingOptimum
