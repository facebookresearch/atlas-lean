/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Choosing a sequence of reviews with reimbursable fees -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.JointRefundReviewEscalation
open Finset

/-- **Expected net gain of a sequence of reviews with a common refund rule.** Pick
any subset of distinct boards and stop at the first favorable review. A success
pays $V$ and returns every fee paid, including fees of earlier unsuccessful boards.
If all boards fail the applicant loses the sum of the fees. Board $i$ succeeds
independently with probability $p_i$ and charges $a_i$. Order inside the subset
does not change the net gain, since the amount kept on success is always $V$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, specifies independent
randomization. The review and refund terms are specified here. -/
def net {I : Type*} (V : ℝ) (p a : I → ℝ) (S : Finset I) :=
  V - (V+∑ i ∈ S, a i)*∏ i ∈ S, (1 - p i)

/-- **Only a full review sequence can break even while shorter attempts lose.**
For positive fees, independent success probabilities strictly between zero and one,
any optimal subset is a cutoff in fee divided by success probability: the cutoff
is the prize plus that subset's total fees. Thus equal ratios cannot be split by
an optimum. Checking whether just one more review is worthwhile can nevertheless
miss arbitrarily long viable sequences. For any $n+1$ identical boards each with
success probability one half, set the prize to one and each fee to
$(2^{n+1}-1)/(n+1)$. Empty and full applications break even; every nonempty
proper subsequence loses strictly.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns randomized
choices. The cutoff and the length obstruction are derived here. -/
theorem sequence {I : Type*} (V : ℝ) (p a : I → ℝ)
    (prob : ∀ i, 0 < p i ∧ p i < 1) (fee : ∀ i, 0 < a i) :
    (∀ S : Finset I, (∀ T, net V p a T≤net V p a S) →
      ∀ i, i ∈ S ↔ a i / p i≤V+∑ j ∈ S, a j) ∧
      ∀ n : ℕ, let A := ((2 : ℝ) ^ (n + 1) - 1) / (n + 1)
        let g := fun k : ℕ => 1 - (1 + k * A) * (1 / 2 : ℝ) ^ k
        g 0=0 ∧ g (n + 1)=0 ∧ ∀ k, 0<k → k<n + 1 → g k<0 := by
  classical
  constructor
  · let fail := fun T : Finset I => ∏ j ∈ T, (1 - p j)
    have pos T : 0<fail T := prod_pos (fun j _ => sub_pos.mpr (prob j).2)
    have jump T i (absent : i ∉ T) : net V p a (insert i T) - net V p a T=
        fail T * (p i * (V+∑ j ∈ T, a j) - a i * (1 - p i)) := by
      dsimp [net, fail]; rw [sum_insert absent, prod_insert absent]; ring
    intro S opt i; constructor
    · intro member; let R := S.erase i
      have ne : i ∉ R := by simp [R]
      have ins : insert i R=S := insert_erase member
      have larger := opt R; have e := jump R i ne; rw [ins] at e
      have sum : a i + (∑ j ∈ R, a j)=∑ j ∈ S, a j := by rw [← sum_insert ne, ins]
      apply (div_le_iff₀ (prob i).1).2
      by_contra! bad
      have neg : p i * (V+∑ j ∈ R, a j) - a i * (1 - p i)<0 := by
        nlinarith only [bad, congrArg (p i*·) sum]
      linarith only [e, larger, mul_neg_of_pos_of_neg (pos R) neg]
    · intro low; by_contra absent
      have e := jump S i absent; have le := opt (insert i S)
      have pi := (div_le_iff₀ (prob i).1).1 low
      have pay : 0<p i * (V+∑ j ∈ S, a j) - a i * (1 - p i) := by
        nlinarith only [pi, mul_pos (prob i).1 (fee i)]
      linarith only [e, le, mul_pos (pos S) pay]
  · let rate := fun k : ℕ => ((2 : ℝ) ^ (k + 1) - 1) / (k + 1)
    have increase : StrictMono rate := by
      apply strictMono_nat_of_lt_succ; intro k
      dsimp [rate]; push_cast; apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      rw [show k + 1 + 1=(k + 1) + 1 by rfl, pow_succ (2 : ℝ) (k + 1)]
      nlinarith only [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ)≤k)
        (pow_nonneg (by norm_num : (0 : ℝ)≤2) (k + 1))]
    intro n A g; have den : (0 : ℝ)<n + 1 := by positivity
    have paid : A * (n + 1)=(2 : ℝ) ^ (n + 1) - 1 := div_mul_cancel₀ _ den.ne'
    have cancel k : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k=1 := by rw [← mul_pow]; norm_num
    refine ⟨by simp [g], ?_, ?_⟩
    · dsimp [g]; push_cast; rw [mul_comm ((n : ℝ) + 1) A, paid]; norm_num
      exact sub_eq_zero.mpr (cancel (n + 1)).symm
    · rintro (_|k) kp lt
      · omega
      · have small : rate k<rate n := increase (by omega)
        have pden : (0 : ℝ)<k + 1 := by positivity
        have e : (2 : ℝ) ^ (k + 1) - 1<A * (k + 1) := (div_lt_iff₀ pden).1 small
        have prod := mul_lt_mul_of_pos_right e (by positivity : 0<(1 / 2 : ℝ) ^ (k + 1))
        dsimp [g]; push_cast; nlinarith only [prod, cancel (k + 1)]

end MathlibExt.GameTheory.JointRefundReviewEscalation
