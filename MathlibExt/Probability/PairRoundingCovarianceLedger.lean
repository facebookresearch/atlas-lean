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
# Pairwise covariance accounting for dependent rounding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Vadhan controls averages with pairwise independent observations. This finite tree instead produces
negative dependence and an exact per-pair correction.
-/

@[expose] public section
namespace MathlibExt.Probability.PairRoundingCovarianceLedger
variable {I : Type*} [DecidableEq I]

/-- **Tree of balanced pair transfers.** An internal node chooses two distinct coordinates
and moves mass in one of two opposite directions. Its left probability is $p$, with both
outcomes' signed transfers having mean zero. The tree can depend on all previous branches.
The definition tracks real values: staying in the unit interval and ending at integral values
are additional conditions for a particular rounding algorithm, not required for the identities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
The book analyzes randomness-efficient averages. This finite recursive pair perturbation and its
assumptions are local. -/
inductive Plan (I : Type*) where
  | stop
  | move (i j : I) (distinct : i ≠ j) (p a b : ℝ) (prob : 0 ≤ p ∧ p ≤ 1)
      (center : p*a+(1-p)*b=0) (left right : Plan I)

/-- **Direction of a transfer.** Give the first coordinate coefficient one, the other
coefficient minus one, and all remaining coordinates zero. Summing a realized transfer
therefore gives zero on finite coordinate spaces when the endpoints are distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Vadhan discusses coordinate sums of random observations. This signed pair direction is defined
for the rounding model. -/
def sign (i j k : I) : ℝ := (if k=i then 1 else 0)-(if k=j then 1 else 0)

/-- **Terminal expectation.** Starting from the specified real coordinate vector, evaluate
an arbitrary terminal statistic after the random pair moves. A leaf returns the current
statistic. All expectations are finite sums over branches.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
The source controls sums of samples. Here the probability space is a finite tree of
mean-preserving transfers. -/
noncomputable def expect (x : I → ℝ) (F : (I → ℝ) → ℝ) : Plan I → ℝ
  | .stop => F x
  | .move i j _ p a b _ _ l r => p*expect (fun k ↦ x k+a*sign i j k) F l +
      (1-p)*expect (fun k ↦ x k+b*sign i j k) F r

/-- **Pair-specific charge.** Whenever a node moves the two specified coordinates,
charge its local second moment of transfer. At every node include the probability-weighted
future charges. No charge is assessed merely because one of the two coordinates moves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Vadhan uses second moments for pairwise independent samples. This charge records the negative
covariance induced by a paired adjustment. -/
noncomputable def debit (u v : I) : Plan I → ℝ
  | .stop => 0
  | .move i j _ p a b _ _ l r => (if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then p*a^2+(1-p)*b^2 else 0) +
      p*debit u v l+(1-p)*debit u v r

/-- **Exact terminal covariance ledger.** In any finite tree of opposite centered
transfers, each coordinate's expected terminal value equals its starting value. For two
distinct coordinates, the initial product minus the expected terminal product is exactly
the nonnegative pair charge. Thus every pair has nonpositive covariance, even if later
pairs and their step sizes depend on earlier choices. For binary terminal values the product
is the indicator that both coordinates are selected. This does not assert full independence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Proposition 3.28 analyzes pairwise independent variables. The exact covariance loss for dependent
rounding trees is derived here instead. -/
theorem account (T : Plan I) (x : I → ℝ) (u v : I) (ne : u ≠ v) :
    expect x (fun z ↦ z u) T=x u ∧
      x u*x v-expect x (fun z ↦ z u*z v) T=debit u v T ∧ 0 ≤ debit u v T := by
  induction T generalizing x with
  | stop => simp [expect,debit]
  | move i j ij p a b prob center l r il ir =>
    let X := fun k ↦ x k+a*sign i j k; let Y := fun k ↦ x k+b*sign i j k
    obtain ⟨ml,sl,nl⟩ := il X; obtain ⟨mr,sr,nr⟩ := ir Y
    have prod : sign i j u*sign i j v = if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then -1 else 0 := by
      unfold sign; split_ifs <;> grind
    have localEq : x u*x v-(p*(X u*X v)+(1-p)*(Y u*Y v)) =
        if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then p*a^2+(1-p)*b^2 else 0 := by
      have e : x u*x v-(p*(X u*X v)+(1-p)*(Y u*Y v)) =
          -(p*a^2+(1-p)*b^2)*(sign i j u*sign i j v) := by
        dsimp [X,Y]; linear_combination -(x u*sign i j v+x v*sign i j u)*center
      rw [e,prod]; split_ifs <;> ring
    have nc : 0 ≤ (if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then p*a^2+(1-p)*b^2 else 0) := by
      split_ifs; · exact add_nonneg (mul_nonneg prob.1 (sq_nonneg _))
                       (mul_nonneg (sub_nonneg.mpr prob.2) (sq_nonneg _))
      · rfl
    constructor
    · change p*expect X _ l+(1-p)*expect Y _ r=_; rw [ml,mr]; dsimp [X,Y]
      linear_combination sign i j u*center
    · change _ - (p*expect X _ l+(1-p)*expect Y _ r)=_ ∧ _
      dsimp only [debit]; constructor
      · have h₁ := congrArg (fun z : ℝ ↦ p*z) sl
        have h₂ := congrArg (fun z : ℝ ↦ (1-p)*z) sr
        linarith only [localEq,h₁,h₂]
      · exact add_nonneg (add_nonneg nc (mul_nonneg prob.1 nl))
          (mul_nonneg (sub_nonneg.mpr prob.2) nr)

/-- **No downstream variation in the total.** On finitely many coordinates the sum is
preserved at every branch, so the expectation of any real function of the terminal sum is
its value on the initial sum. This does not require the terminal coordinates to be bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
The fixed-total property for paired transfers is derived here, not from independent trials. -/
theorem total [Fintype I] (T : Plan I) (x : I → ℝ) (g : ℝ → ℝ) :
    expect x (fun y ↦ g (∑ i,y i)) T=g (∑ i,x i) := by
  induction T generalizing x with
  | stop => rfl
  | move i j _ p a b _ _ l r il ir =>
    have zero : (∑ k,sign i j k)=0 := by simp [sign,Finset.sum_sub_distrib]
    simp only [expect,il,ir,Finset.sum_add_distrib,← Finset.mul_sum,zero,mul_zero,add_zero]; ring

end MathlibExt.Probability.PairRoundingCovarianceLedger
