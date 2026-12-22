/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Periodic failures with a hidden starting phase

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan studies independent
repeated decisions and samples. The four-phase survival experiment and its inverse fibers are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourPhaseSurvivalFibers

/-- **Survival from a specified phase.** Multiply successive failure probabilities,
rotating the four rates after each trial, and assign survival one at time zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan uses independent
repetitions. This four-phase schedule is defined here. -/
def run : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0,_,_,_,_ => 1
  | n+1,a,b,c,d => a*run n b c d a

/-- **Four times the pooled survival probability.** Choose one of four cycle
phases uniformly, then require failure at each successive trial. The conditional failure
probabilities rotate in fixed order; multiplying along each start gives its survival chance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan considers independent
repetitions. The hidden starting phase and pooled clock reading are defined here. -/
def pooled (a b c d : ℝ) (n : ℕ) :=
  run n a b c d+run n b c d a+run n c d a b+run n d a b c

/-- **Opposite sums and scaled opposite products classify a four-phase clock.**
For strictly positive failure rates the full pooled survival sequence is determined by
its first four positive-time readings. Two rate cycles agree precisely when their unordered
pair of opposite sums agrees and their unordered pair of opposite products, each multiplied
by the other opposite sum, agrees. After aligning unequal sums, this leaves at most the
original two opposite products or their scaled exchange. Only real roots in the permitted
probability range are used to turn these summaries back into rates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan discusses independent
trials in error reduction and sampling. This periodic survival inverse is proved here. -/
theorem classify (a b c d A B C D : ℝ) (x : 0 < a + c) (y : 0 < b + d) :
    let pair := fun u v U V : ℝ ↦ (u=U ∧ v=V) ∨ (u=V ∧ v=U)
    let same := ∀ n,pooled a b c d n=pooled A B C D n
    let four := ∀ n,n ≤ 4 → pooled a b c d n=pooled A B C D n
    (same ↔ four) ∧ (four ↔ pair (a+c) (b+d) (A+C) (B+D) ∧
      pair (a*c*(b+d)) (b*d*(a+c)) (A*C*(B+D)) (B*D*(A+C))) := by
  intro pair same four
  have inv (u v U V : ℝ) : pair u v U V ↔ u+v=U+V ∧ u*v=U*V := by
    constructor
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring
    · rintro ⟨s,p⟩; have z : (u-U)*(u-V)=0 := by linear_combination u*s-p
      rcases mul_eq_zero.mp z with e|e
      · left; exact ⟨sub_eq_zero.mp e,by linarith only [s,e]⟩
      · right; exact ⟨sub_eq_zero.mp e,by linarith only [s,e]⟩
  have lap (u v w z : ℝ) n : pooled u v w z (n+4)=(u*v*w*z)*pooled u v w z n := by
    dsimp [pooled,run]; ring
  have prod (h : four) : a*b*c*d=A*B*C*D := by
    have e := h 4 (by decide); dsimp [pooled,run] at e; linear_combination e/4
  refine ⟨⟨fun h n _ ↦ h n,?_⟩,?_⟩
  · intro f n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases le : n ≤ 4; · exact f n le
      have eq := ih (n-4) (by omega); have e := lap a b c d (n-4); have E := lap A B C D (n-4)
      rw [show n-4+4=n by omega] at e E; rw [e,E,eq,prod f]
  · rw [inv,inv]; constructor
    · intro f; have s := f 1 (by decide); have t := f 2 (by decide); have r := f 3 (by decide)
      dsimp [pooled,run] at s t r; have p := prod f
      have sums : (a+c)*(b+d)=(A+C)*(B+D) := by linear_combination t
      refine ⟨⟨by linear_combination s,sums⟩,⟨by linear_combination r,?_⟩⟩
      linear_combination (a+c)*(b+d)*p+(A*B*C*D)*sums
    · rintro ⟨⟨s,sums⟩,r,weighted⟩; have p : a*b*c*d=A*B*C*D := by
        apply mul_left_cancel₀ (mul_pos x y).ne'; linear_combination weighted-(A*B*C*D)*sums
      intro n le; interval_cases n <;> dsimp [pooled,run] <;>
        first | linear_combination s | linear_combination sums | linear_combination r |
          linear_combination 4*p

end MathlibExt.Probability.FourPhaseSurvivalFibers
