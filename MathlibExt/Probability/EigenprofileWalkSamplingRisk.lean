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
# Finite-horizon risk for a walk eigenfunction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Theorem 4.22, p. 98. Vadhan bounds
concentration for walks using spectral expansion. The exact finite-horizon second moment for a
single real eigenprofile is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.EigenprofileWalkSamplingRisk
open Finset
variable {I : Type*} [Fintype I]

/-- **Conditional first and second moments.** Accumulate a real score at the current
state and then continue for one fewer observation. For a finite stochastic row table the
two components give the conditional mean and raw second moment of the path sum. An empty
observation window has both moments zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Theorem 4.22, p. 98. Vadhan estimates
averages along expander walks. This recursion evaluates moments of a path sum exactly. -/
noncomputable def moments (P : I → I → ℝ) (f : I → ℝ) : ℕ → I → ℝ × ℝ
  | 0,_ => (0,0)
  | n+1,i => let z := ∑ j,P i j*(moments P f n j).1
             (f i+z, f i^2 + 2*f i*z + ∑ j,P i j*(moments P f n j).2)

/-- **Signed-lag risk for one eigenprofile.** In a finite walk with a stationary initial
law, let the centered real score be a right eigenfunction with real eigenvalue $r$. For
$n$ observations its conditional mean from $i$ is the geometric sum through exponent $n-1$
times the current score. Its stationary mean is zero and its variance is the one-step second
moment times an explicit sum of signed powers of $r$. Dividing by $n^2$ gives mean-square
error of the average for positive $n$. The identities need no reversibility: the displayed
stationarity and eigenfunction equations suffice algebraically; the walk interpretation
assumes nonnegative normalized initial and transition laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Theorem 4.22, p. 98. Theorem 4.22 is a
concentration bound. The exact second moment and the contribution of negative lag correlations
are derived here. -/
theorem finiteRisk (P : I → I → ℝ) (μ f : I → ℝ) (r : ℝ)
    (stat : ∀ j, (∑ i, μ i * P i j) = μ j) (cent : (∑ i, μ i * f i) = 0)
    (eig : ∀ i, (∑ j, P i j * f j) = r * f i) (n : ℕ) :
    let G := fun m : ℕ ↦ ∑ k ∈ range m,r^k
    (∀ i, (moments P f n i).1=G n*f i) ∧ (∑ i,μ i*(moments P f n i).1)=0 ∧
      (∑ i,μ i*(moments P f n i).2) = (∑ m ∈ range n,(1+2*r*G m))*(∑ i,μ i*f i^2) := by
  intro G
  have shift m : G (m+1)=1+r*G m := by
    dsimp [G]; rw [sum_range_succ']; simp_rw [pow_succ',← mul_sum]; ring
  have first (m : ℕ) (i : I) : (moments P f m i).1=G m*f i := by
    induction m generalizing i with
    | zero => simp [moments,G]
    | succ m ih =>
      simp only [moments,ih,← mul_assoc]
      simp_rw [show ∀ j, P i j*G m*f j = G m*(P i j*f j) by intros; ring,← mul_sum,eig,shift]; ring
  have push (g : I → ℝ) : (∑ i,μ i*∑ j,P i j*g j)=∑ j,μ j*g j := by
    simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul,stat]
  have cond m i : (∑ j,P i j*(moments P f m j).1) = G m*r*f i := by
    simp_rw [first,show ∀ j, P i j*(G m*f j)=G m*(P i j*f j) by intros; ring,← mul_sum,eig]; ring
  refine ⟨first n,?_,?_⟩
  · simp_rw [first,show ∀ i, μ i*(G n*f i)=G n*(μ i*f i) by intros; ring,← mul_sum,cent,mul_zero]
  · induction n with
    | zero => simp [moments]
    | succ n ih =>
      have localEq i : μ i*(moments P f (n+1) i).2 =
          (1+2*r*G n)*(μ i*f i^2) + μ i*(∑ j,P i j*(moments P f n j).2) := by
        simp only [moments,cond]; ring
      simp_rw [localEq]; rw [sum_add_distrib,← mul_sum,push,ih,sum_range_succ]; ring

end MathlibExt.Probability.EigenprofileWalkSamplingRisk
