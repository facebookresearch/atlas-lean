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
# Calibration from parity of all visited states

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walk transitions by a matrix. The
cumulative sign observations and the exceptional geometric family are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CumulativeWalkParityFibers

/-- **Conditional prefix products from each of two starting signs.** The transition
probabilities to the positive sign are $a$ from positive and $b$ from negative.
Include the starting sign whenever the prefix is nonempty. The empty product is one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes directed walk evolution by transition
weights. This sign-product observation is defined here. -/
def arms (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | n+1 => let z := arms a b n
           (a*z.1+(1-a)*z.2,-(b*z.1+(1-b)*z.2))

/-- **Expected signed parity of all sites in the observed prefix.** The walk starts
positive with weight $u$. Only the expectation of the full product is retained;
neither the endpoint nor the signs at separate sites are reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks started from a distribution. The
cumulative parity channel is defined here. -/
def parity (u a b : ℝ) (n : ℕ) := u*(arms a b n).1+(1-u)*(arms a b n).2

/-- **Three prefix parities classify the entire two-state history.** For two binary
walks, equality at lengths one through three is equivalent to equality at every
length. The starting positive weight is identified. Outside the exceptional equation
$m^2=(a+b-1)m+a-b$, where $m=2u-1$, both transition probabilities are identified as
well. On that equation, precisely the alternative transitions satisfying the same
equation are indistinguishable. All weights can be arbitrary reals for this identity;
the probabilistic interpretation takes them in the unit interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses a transition matrix to describe a walk. The
prefix-parity calibration and its exceptional family are proved here. -/
theorem classify (u a b U A B : ℝ) :
    let m := 2*u-1
    let short := ∀ n : ℕ,1≤n → n≤3 → parity u a b n=parity U A B n
    let exceptional := fun x y : ℝ ↦ (x+y-1)*m+(x-y)=m^2
    (short ↔ u=U ∧ ((a=A ∧ b=B) ∨ exceptional a b ∧ exceptional A B)) ∧
      (short ↔ ∀ n,parity u a b n=parity U A B n) := by
  intro m short exceptional
  have init u a b : parity u a b 0=1 := by simp [parity,arms]
  have first u a b : parity u a b 1=2*u-1 := by simp [parity,arms]; ring
  have recu u a b n : parity u a b (n+2)=
      (a+b-1)*parity u a b (n+1)+(a-b)*parity u a b n := by
    dsimp only [parity,arms]; ring
  have two u a b : parity u a b 2=(a+b-1)*(2*u-1)+(a-b) := by
    rw [recu u a b 0,first,init]; ring
  have forward (h : short) : u=U ∧ ((a=A ∧ b=B) ∨ exceptional a b ∧ exceptional A B) := by
    have one := h 1 (by decide) (by decide); rw [first,first] at one
    have eqU : u=U := by linarith
    subst U
    have l := h 2 (by decide) (by decide); have r := h 3 (by decide) (by decide)
    rw [recu u a b 1,recu u A B 1,first,first,← l] at r
    let y := parity u a b 2
    have left : (a+b-1)*m+(a-b)=y := (two ..).symm
    have right : (A+B-1)*m+(A-B)=y := (two ..).symm.trans l.symm
    have factor : ((a+b)-(A+B))*(y-m^2)=0 := by
      change (a+b-1)*y+(a-b)*m=(A+B-1)*y+(A-B)*m at r
      linear_combination r-m*(left-right)
    refine ⟨rfl,?_⟩; rcases mul_eq_zero.mp factor with sum|zero
    · left; have eq := sub_eq_zero.mp sum
      have diff : a-b=A-B := by linear_combination left-right-m*sum
      exact ⟨by linarith,by linarith⟩
    · right; exact ⟨left.trans (sub_eq_zero.mp zero),right.trans (sub_eq_zero.mp zero)⟩
  have geom x y (h : exceptional x y) (n : ℕ) : parity u x y n=m^n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [init]
    | one => simp [first,m]
    | more n ih jh => rw [recu,jh,ih,pow_succ m (n+1),pow_succ m n]; dsimp only [exceptional] at h
                      linear_combination m^n*h
  have all (h : u=U ∧ ((a=A ∧ b=B) ∨ exceptional a b ∧ exceptional A B)) n :
      parity u a b n=parity U A B n := by
    rcases h with ⟨rfl,⟨rfl,rfl⟩|⟨h,k⟩⟩
    · rfl
    · rw [geom _ _ h,geom _ _ k]
  exact ⟨⟨forward,fun h n _ _ ↦ all h n⟩,⟨fun h ↦ all (forward h),fun h n _ _ ↦ h n⟩⟩

end MathlibExt.Probability.CumulativeWalkParityFibers
