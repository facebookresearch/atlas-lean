/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Approximation of walks by binary blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37. Vadhan describes row evolution and bounds
spectral contraction for regular graphs. The minimax binary approximation and defect recurrence
here are local.
-/

@[expose] public section
namespace MathlibExt.Probability.BinaryBlockWalkApproximation
open Finset
variable {I : Type*} [Fintype I]

/-- **Chance of the next visible one.** Sum a hidden state's transition row over all
destinations labelled true. States with the same current label can have different values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37. Vadhan describes row transition matrices. This
two-block observable is used here. -/
noncomputable def chance (P : I → I → ℝ) (label : I → Bool) (i : I) := ∑ j with label j, P i j

omit [Fintype I] in
/-- **Best one-number prediction on a block.** On any finite nonempty family of states
with real next-step predictions, the midpoint of the extreme values minimizes worst absolute
error and is the only minimizer. The attained error is half the block's range, zero exactly
when all these predictions coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37. The source bounds mixing with an operator
norm. This minimax approximation of one binary block is derived here. -/
theorem midpoint (S : Finset I) (hs : S.Nonempty) (v : I → ℝ) :
    let L := S.inf' hs v; let H := S.sup' hs v
    (∀ i ∈ S, |v i - (H+L)/2| ≤ (H-L)/2) ∧ ∀ a d : ℝ, (∀ i ∈ S, |v i-a| ≤ d) →
      (H-L)/2 ≤ d ∧ (d=(H-L)/2 → a=(H+L)/2) := by
  intro L H; constructor
  · intro i hi; rw [abs_le]; have le : L ≤ v i := inf'_le _ hi; have ge : v i ≤ H := le_sup' _ hi
    constructor <;> linarith
  · intro a d hd; obtain ⟨x,hx,ex⟩ := exists_mem_eq_inf' hs v
    obtain ⟨y,hy,ey⟩ := exists_mem_eq_sup' hs v; have lo := (abs_le.mp (hd x hx)).1
    have hi := (abs_le.mp (hd y hy)).2; change L=v x at ex; change H=v y at ey
    rw [ex,ey]; constructor
    · linarith
    · intro e; linarith

/-- **Binary affine forecast.** If the last reported label is true with probability $x$,
and the two fitted conditional probabilities for the next true label are $a,b$, the forecast
is $a+(b-a)x$. The coefficient magnitude controls propagation of errors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37. The row-update convention comes from the
source; the fitted binary model and defect bound are local. -/
noncomputable def forecast (a b x : ℝ) := a + (b-a)*x

/-- **One-step error from an arbitrary hidden law.** For nonnegative unit-mass weights on a
finite hidden space and a binary label, compare the actual next true mass to the two-state
forecast. If every row differs from its label's fitted prediction by at most $d$, then the
absolute discrepancy is at most $d$, even when the distribution inside a block changes with
the past. Apply the midpoint result to choose the two predictions when both blocks occur.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37. The book evolves an exact graph-walk law. The
approximate two-state prediction for arbitrary within-block mixtures is derived here. -/
theorem oneStep (p : I → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (label : I → Bool)
    (P : I → I → ℝ) (a b d : ℝ) (err : ∀ i, |chance P label i - (if label i then b else a)| ≤ d) :
    |(∑ i, p i * chance P label i) - forecast a b (∑ i with label i, p i)| ≤ d := by
  let f := fun i ↦ if label i then b else a
  have e : (∑ i, p i*f i) = forecast a b (∑ i with label i, p i) := by
    have pt i : p i*f i = a*p i + (b-a)*(if label i then p i else 0) := by
      dsimp [f]; cases label i <;> simp <;> ring
    simp_rw [pt]; rw [sum_add_distrib,← mul_sum,← mul_sum,h1,mul_one,sum_filter]; rfl
  rw [← e,← sum_sub_distrib]; apply le_trans (abs_sum_le_sum_abs ..)
  calc (∑ i, |p i*chance P label i-p i*f i|) ≤ ∑ i, p i*d := by
         apply sum_le_sum; intro i _; rw [← mul_sub,abs_mul,abs_of_nonneg (h0 i)]
         exact mul_le_mul_of_nonneg_left (err i) (h0 i)
       _ = d := by rw [← sum_mul,h1,one_mul]

/-- **Finite-horizon forecast error.** Suppose an actual binary mass trajectory makes at
most error $d$ at each forecast step, as ensured by the row test for any sequence of hidden
laws. After $n$ steps the discrepancy from the iterated fitted forecast is at most the
initial error times $|b-a|^n$ plus $d$ times the first $n$ powers of $|b-a|$. The formula
also covers a noncontracting coefficient, and needs no stationary law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37. Lemma 2.51 iterates an exact spectral
contraction. This scalar accumulated approximation-error estimate is derived here. -/
theorem horizon (a b d z : ℝ) (x : ℕ → ℝ)
    (step : ∀ n, |x (n + 1) - forecast a b (x n)| ≤ d) (n : ℕ) :
    |x n - (forecast a b)^[n] z| ≤ |b-a|^n*|x 0-z| + d * ∑ j ∈ range n, |b-a|^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']; let y := (forecast a b)^[n] z
    have e : forecast a b (x n)-forecast a b y = (b-a)*(x n-y) := by unfold forecast; ring
    have tri := abs_sub_le (x (n+1)) (forecast a b (x n)) (forecast a b y)
    rw [e,abs_mul] at tri
    have m := mul_le_mul_of_nonneg_left ih (abs_nonneg (b-a))
    have geom : (∑ j ∈ range (n+1), |b-a|^j) = 1 + |b-a| * ∑ j ∈ range n, |b-a|^j := by
      rw [sum_range_succ',pow_zero,mul_sum]; simp_rw [pow_succ']; ring
    rw [geom,pow_succ]; change |x (n+1)-forecast a b y| ≤ _; change _ * |x n-y| ≤ _ at m
    linarith [step n]

end MathlibExt.Probability.BinaryBlockWalkApproximation
