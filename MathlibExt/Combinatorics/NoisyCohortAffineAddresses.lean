/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

/-!
# Unseen affine addresses behind noisy cohort moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, Construction 3.23, p. 65. Vadhan constructs affine hash addresses over finite fields. This
real-valued cohort mixture and its unknown noise floor are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.NoisyCohortAffineAddresses

/-- **Variance at a known cohort mean between two unseen affine addresses.** At key
$x$, the addresses are $ax+b\pm(ux+v)$. Their two-point mixture of mean $m$ has
variance equal to the product of its two endpoint gaps. Add the same independent
noise variance $t$ in every cohort. The expression extends to all real $m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, Construction 3.23, p. 65. Vadhan constructs affine hash addresses over a finite field. The
real two-address cohort-variance model with an unknown floor is defined here. -/
def variance (a b u v t x m : ℝ) := t+(u*x+v)^2-(m-(a*x+b))^2

/-- **Two cohort means at each of three keys calibrate the unseen addresses and floor.**
At each of the keys $-1,0,1$ the two measured means differ, and the reference
address slopes differ. Shared cohort means and equal variances force the same
central line, noise variance, and half-difference line up to its global sign.
Thus the unobserved affine addresses agree up to exchanging their names. The last
clause gives distinct parallel pairs with equal readings at both interior means
at every key; here the gap can trade against the noise floor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, Construction 3.23, p. 65. Vadhan uses known affine hash maps. This inverse with unknown
mixing proportions, unobserved endpoints and a variance floor is derived here. -/
theorem calibrate (a b u v t A B U V T : ℝ) (m n : ℝ → ℝ) (tilt : u ≠ 0) :
    let S : Finset ℝ := {-1,0,1}
    ((∀ x∈S,m x≠n x) → ((∀ x∈S,∀ z∈({m x,n x} : Finset ℝ),
      variance a b u v t x z=variance A B U V T x z) ↔
      a=A ∧ b=B ∧ t=T ∧ ((u=U ∧ v=V) ∨ (u= -U ∧ v= -V)))) ∧
      ∀ x : ℝ,∀ z∈({x-1/2,x+1/2}:Finset ℝ),variance 1 0 0 1 3 x z=variance 1 0 0 2 0 x z := by
  classical
  intro S; constructor
  · intro sep; constructor
    · intro obs
      have center x (hx : x∈S) : a*x+b=A*x+B := by
        have e := obs x hx (m x) (by simp); have f := obs x hx (n x) (by simp)
        dsimp only [variance] at e f; apply mul_right_cancel₀ (sub_ne_zero.mpr (sep x hx))
        linear_combination (e-f)/2
      have z := center 0 (by norm_num [S]); have g := center 1 (by norm_num [S])
      have bb : b=B := by linarith only [z]
      subst B
      have aa : a=A := by linarith only [g]
      subst A
      have poly x (hx : x∈S) : t+(u*x+v)^2=T+(U*x+V)^2 := by
        have e := obs x hx (m x) (by simp); dsimp only [variance] at e; linear_combination e
      have l := poly (-1) (by norm_num [S])
      have r := poly 1 (by norm_num [S])
      have o := poly 0 (by norm_num [S])
      have sqr : u^2=U^2 := by linear_combination (l+r-2*o)/2
      have prod : u*v=U*V := by linear_combination (r-l)/4
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with h|h
      · subst U; have e := mul_left_cancel₀ tilt prod; subst V
        exact ⟨rfl,rfl,by linarith only [o],.inl ⟨rfl,rfl⟩⟩
      · have e : v= -V := by apply mul_left_cancel₀ tilt; rw [h] at prod ⊢; linarith only [prod]
        rw [e] at o; exact ⟨rfl,rfl,by linarith only [o],.inr ⟨h,e⟩⟩
    · rintro ⟨rfl,rfl,rfl,⟨rfl,rfl⟩|⟨h,e⟩⟩ x _ z _
      · rfl
      · rw [h,e]; dsimp only [variance]; ring
  · intro x z _; dsimp only [variance]; ring

end MathlibExt.Combinatorics.NoisyCohortAffineAddresses
