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
# Recovering reflected words when the lesser symbol is suppressed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents messages by polynomial evaluation. The
reflected mate and suppression of the lesser symbol are introduced here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.MaxOnlyReflectionWordExposures
open Polynomial

/-- **Upper symbol of a polynomial and its hidden reflected mate.**
At a real address $x$, evaluate the word at $x$ and $2c-x$ and keep only
the larger result. Neither the discarded value nor which branch won is read.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial values as symbols. Here a second,
reflected address is queried and its result competes for the same output slot. -/
noncomputable def upper (p : ℝ[X]) (c x : ℝ) := max (p.eval x) (p.eval (2*c-x))

private noncomputable def mate (p : ℝ[X]) (c : ℝ) := p.comp (C (2*c)-X)
private theorem atKey (p : ℝ[X]) (c x : ℝ) : (mate p c).eval x=p.eval (2*c-x) := by simp [mate]
private theorem deg (p : ℝ[X]) (c : ℝ) : (mate p c).natDegree≤p.natDegree := by
  have h : (C (2*c)-X : ℝ[X]).natDegree≤1 := by
    apply (natDegree_sub_le _ _).trans
    simp only [natDegree_C,natDegree_X]; decide
  exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree h)
private theorem invol (p : ℝ[X]) (c : ℝ) : mate (mate p c) c=p := by
  apply Polynomial.funext; intro x; rw [atKey,atKey]; congr 1; ring
private theorem center (p : ℝ[X]) (c C : ℝ) (nc : p ≠ Polynomial.C (p.eval 0))
    (h : mate p c = mate p C) : c = C := by
  by_contra ne
  let v := 2*(C-c)
  have nz : v≠0 := by
    dsimp [v]
    intro z
    apply ne
    linarith only [z]
  have per : Function.Periodic (fun x : ℝ ↦ p.eval x) v := by
    intro x; have e := congrArg (Polynomial.eval (2*c-x)) h; rw [atKey,atKey] at e
    change p.eval (x+v)=p.eval x
    rw [show x+v=2*C-(2*c-x) by dsimp [v]; ring,←e]; congr 1; ring
  apply nc; apply p.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f:=fun n : ℕ ↦ (n:ℝ)*v) ?_).mono
  · rintro _ ⟨n,rfl⟩; simpa using per.nat_mul n 0
  · intro i j eq; exact_mod_cast mul_right_cancel₀ nz eq

/-- **Unequal exposure quotas identify the hidden center without seeing the lower symbols.**
Compare real polynomials of degree at most $d$ with possibly different mirror
centers. On more than $2d$ keys the reference original strictly wins; on
more than $d$ further keys its reflected mate strictly wins. The sets are
finite and readings agree on both, with no exposure information required
about the rival. Then the centers agree and the rival word is the original
or its reflection. One mate-winning key does not suffice even with every
negative address available: the displayed negative square fits centers one
and two there and at three, where the reflected value strictly wins in both.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes by polynomial evaluation. The two exposure
conditions compensate for observing only a maximum at each probe. -/
theorem recover (p q : ℝ[X]) (c C : ℝ) (d : ℕ) (S T : Finset ℝ)
    (degree : p.natDegree ≤ d ∧ q.natDegree ≤ d) (many : 2 * d < S.card ∧ d < T.card)
    (first : ∀ x ∈ S, p.eval (2 * c - x) < p.eval x)
    (second : ∀ x ∈ T, p.eval x < p.eval (2 * c - x)) :
    ((∀ x∈S∪T,upper p c x=upper q C x) ↔ c=C ∧ (q=p ∨ q=p.comp (Polynomial.C (2*c)-X))) ∧
      (let f : ℝ[X] := -(X^2); (∀ x≤0,upper f 1 x=upper f 2 x) ∧
       upper f 1 3=upper f 2 3 ∧ f.eval 3<upper f 1 3) := by
  classical
  have nc : p≠Polynomial.C (p.eval 0) := by
    obtain ⟨x,h⟩ := Finset.card_pos.mp (by omega : 0<S.card)
    intro e; have z := first x h; rw [e] at z; simp at z
  have win (x : ℝ) : upper q C x=q.eval x ∨ upper q C x=(mate q C).eval x := by
    rw [atKey]; exact max_choice _ _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs; let F := (p-q)*(p-mate q C)
    have dh : F.natDegree≤2*d := natDegree_mul_le.trans (by
      have a := natDegree_sub_le p q
      have b := natDegree_sub_le p (mate q C)
      have z := deg q C
      omega)
    have zero : F=0 := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S _ (by simp; omega)
      intro x hx
      have eq := obs x (Finset.mem_union_left _ hx)
      rw [upper,max_eq_left (first x hx).le] at eq
      dsimp only [F]; simp only [eval_mul,eval_sub,eval_zero,mul_eq_zero,sub_eq_zero]
      exact (win x).imp eq.trans eq.trans
    have branch (r u : ℝ[X]) (hr : p=r) (bd : u.natDegree≤d)
        (row : ∀ x,upper q C x=max (r.eval x) (u.eval x)) : mate p c=u := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T _ (by have h := deg p c; omega)
      intro x hx; have eq := obs x (Finset.mem_union_right _ hx); rw [row,←hr] at eq
      have lt := second x hx; rw [upper,max_eq_right lt.le] at eq; rw [atKey]
      rcases max_choice (p.eval x) (u.eval x) with z|z
      · exact (lt.ne (eq.trans z).symm).elim
      · exact eq.trans z
    rcases mul_eq_zero.mp zero with l|l
    · have hpq := sub_eq_zero.mp l
      subst q
      have row x : upper p C x=max (p.eval x) ((mate p C).eval x) := by rw [atKey]; rfl
      have hm := branch p (mate p C) rfl ((deg p C).trans degree.1) row
      exact ⟨center p c C nc hm,Or.inl rfl⟩
    · have hpq := sub_eq_zero.mp l
      have hm := branch (mate q C) q hpq degree.2 (fun x ↦ by rw [atKey,max_comm]; rfl)
      have hr : mate p C=q := by rw [hpq,invol]
      exact ⟨center p c C nc (hm.trans hr.symm),Or.inr hm.symm⟩
  · rintro ⟨rfl,rfl|rfl⟩ x _
    · rfl
    · change upper p c x=upper (mate p c) c x
      simp only [upper,atKey,show 2*c-(2*c-x)=x by ring,max_comm]
  · intro f; refine ⟨fun x hx ↦ ?_,by norm_num [f,upper],by norm_num [f,upper]⟩
    simp only [upper,f,eval_neg,eval_pow,eval_X]
    rw [max_eq_left (by nlinarith),max_eq_left (by nlinarith)]

end MathlibExt.InformationTheory.MaxOnlyReflectionWordExposures
