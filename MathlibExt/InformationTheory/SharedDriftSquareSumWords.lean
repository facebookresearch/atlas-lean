/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Three square readings with a common site offset

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by point values. The
three-square channel and its simultaneous sign ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SharedDriftSquareSumWords
open Polynomial

/-- **Squared readings of two words and their sum with a common site-specific offset.**
The two input values are labeled. A real offset enters all three readings equally,
but the offset may change arbitrarily between distinct sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluation. The coupled
square-sum reader with an additive background is defined here. -/
def readout (p q h : ℝ) := (p^2+h,q^2+h,(p+q)^2+h)

private theorem point (a b c d h k : ℝ) (eq : readout a b h = readout c d k) :
    ((a=c ∧ b=d) ∨ (a= -c ∧ b= -d)) ∧ h=k := by
  simp only [readout,Prod.mk.injEq] at eq; obtain ⟨u,v,w⟩ := eq
  let x := a-c; let y := b-d; let X := a+c; let Y := b+d
  have i : x*X-y*Y=0 := by dsimp [x,X,y,Y]; linear_combination u-v
  have j : (x+y)*X+x*Y=0 := by dsimp [x,X,y,Y]; linear_combination w-v
  by_cases zero : x=0 ∧ y=0
  · obtain ⟨p,q⟩ := zero; change a-c=0 at p; change b-d=0 at q; rw [sub_eq_zero.mp p] at u
    exact ⟨Or.inl ⟨sub_eq_zero.mp p,sub_eq_zero.mp q⟩,by linarith only [u]⟩
  · have nz : x^2+x*y+y^2≠0 := by
      intro z; apply zero
      constructor <;> nlinarith only [z,sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)]
    have zX : X=0 := by apply mul_left_cancel₀ nz; linear_combination x*i+y*j
    have zY : Y=0 := by apply mul_left_cancel₀ nz; linear_combination x*j-(x+y)*i
    change a+c=0 at zX; change b+d=0 at zY
    have ac : a= -c := by linarith only [zX]
    rw [ac] at u
    exact ⟨Or.inr ⟨ac,by linarith only [zY]⟩,by nlinarith only [u]⟩

/-- **Three drifted square words have exactly one global sign ambiguity.** Take two
labeled real polynomials of degree at most $n$ in each model. At more than $2n$
distinct keys, equality of all three readings forces a simultaneous global sign and
identical offsets on those keys. This includes zero polynomials and sites at which
one message vanishes. Nothing is asserted about the background away from sampled keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation words. The global sign and
common-background classification from the three squared symbols is proved here. -/
theorem identify (p q P Q : ℝ[X]) (h k : ℝ → ℝ) (n : ℕ) (S : Finset ℝ)
    (deg : p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ P.natDegree ≤ n ∧ Q.natDegree ≤ n)
    (many : 2 * n < S.card) :
    (∀ x∈S,readout (p.eval x) (q.eval x) (h x)=readout (P.eval x) (Q.eval x) (k x)) ↔
      ((p=P ∧ q=Q) ∨ (p= -P ∧ q= -Q)) ∧ ∀ x∈S,h x=k x := by
  constructor
  · intro eq; have localEq x (hx : x∈S) := point _ _ _ _ _ _ (eq x hx)
    have ext (A B : ℝ[X]) (a : A.natDegree≤2*n) (b : B.natDegree≤2*n)
        (e : ∀ x∈S,A.eval x=B.eval x) : A=B := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : S ↦ (x:ℝ)) Subtype.val_injective
      · exact fun x ↦ e _ x.2
      · simpa only [Fintype.card_coe] using lt_of_le_of_lt (max_le a b) many
    have squares (a b : ℝ[X]) (da : a.natDegree≤n) (db : b.natDegree≤n)
        (e : ∀ x∈S,a.eval x=b.eval x ∨ a.eval x= -b.eval x) : a=b ∨ a= -b := by
      have z : a^2=b^2 := ext _ _ (by rw [natDegree_pow]; omega) (by rw [natDegree_pow]; omega)
        (fun x hx ↦ by simp only [eval_pow]; rcases e x hx with k|k <;> rw [k]; ring)
      have f : (a-b)*(a+b)=0 := by linear_combination z
      rcases mul_eq_zero.mp f with h|h; · exact Or.inl (sub_eq_zero.mp h)
      exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have u := squares p P deg.1 deg.2.2.1 (fun x h ↦ ((localEq x h).1).imp And.left And.left)
    have v := squares q Q deg.2.1 deg.2.2.2 (fun x h ↦ ((localEq x h).1).imp And.right And.right)
    have prod : p*q=P*Q := ext _ _ (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)) (fun x hx ↦ by
        simp only [eval_mul]; rcases (localEq x hx).1 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]; ring)
    refine ⟨?_,fun x hx ↦ (localEq x hx).2⟩
    have mixed (x y : ℝ[X]) (e : x*y= -(x*y)) : x=0 ∨ y=0 := by
      have zero : (2 : ℝ[X])*(x*y)=0 := by linear_combination e
      exact mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (by norm_num))
    rcases u with u|u <;> rcases v with v|v
    · exact .inl ⟨u,v⟩
    · rw [u,v,mul_neg] at prod; rcases mixed P Q prod.symm with z|z <;> simp_all
    · rw [u,v,neg_mul] at prod; rcases mixed P Q prod.symm with z|z <;> simp_all
    · exact .inr ⟨u,v⟩
  · rintro ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),back⟩ x hx <;> simp [readout,back x hx]; ring_nf

end MathlibExt.InformationTheory.SharedDriftSquareSumWords
