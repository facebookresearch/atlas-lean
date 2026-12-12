/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Pointwise upper pivotal counts invert a monotone cube table -/

@[expose] public section
namespace UpDegree
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The upper degree sums the verdict increments over all absent bits.**
For a monotone table with verdicts zero and one this is exactly the number of
coordinates whose insertion changes the verdict.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives Boolean functions. The
directed boundary reading is local. Defined here. -/
def degree (f : Finset I → ℚ) (S : Finset I) := ∑ i ∈ Sᶜ,(f (insert i S)-f S)

/-- **A backward recursion produces a candidate table from a terminal value and upper degrees.**
Evaluate with fuel equal to the number of absent coordinates. The fuel-zero entry
is the prescribed top value.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite Boolean
inputs. The inverse recursion is local. Defined here. -/
def back (d : Finset I → ℚ) (z : ℚ) : Nat → Finset I → ℚ
  | 0,_ => z | k+1,S => ((∑ i ∈ Sᶜ,back d z k (insert i S))-d S)/(Sᶜ.card:ℚ)

/-- **The top verdict and the pointwise upward degrees characterize and recover monotone tables.**
For nonnegative rational proposed readings, feasibility requires zero at the top and
only Boolean values in the reconstructed potential. These conditions suffice. Without
a top reading, two different monotone Boolean realizations must be the two constants.
Monotonicity here means a verdict never falls upon inserting a named coordinate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean tables. The
local measurement inverse is local. Proved here. -/
theorem reconstruct (d : Finset I → ℚ) (non : ∀ S, 0 ≤ d S) (z : ℚ) :
    let P := fun S : Finset I => back d z Sᶜ.card S
    let bit := fun f : Finset I → ℚ => ∀ S,f S=0 ∨ f S=1
    let up := fun f : Finset I → ℚ => ∀ S i,f S≤f (insert i S)
    (∀ f,f univ=z → degree f=d → f=P) ∧
      ((∃ f,bit f ∧ up f ∧ f univ=z ∧ degree f=d) ↔ d univ=0 ∧ bit P) ∧
      ∀ f g,bit f → bit g → degree f=d → degree g=d → f≠g →
        ((∀ S,f S=0) ∧ ∀ S,g S=1) ∨ ((∀ S,f S=1) ∧ ∀ S,g S=0) := by
  classical
  intro P bit up
  have card S i (im : i ∈ (Sᶜ : Finset I)) : (insert i S)ᶜ.card=Sᶜ.card-1 := by
    rw [compl_insert,card_erase_of_mem im]
  have top : P univ=z := by simp [P,back]
  have recurrence S (ne : (Sᶜ : Finset I).Nonempty) :
      P S=((∑ i ∈ Sᶜ,P (insert i S))-d S)/(Sᶜ.card:ℚ) := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ne).ne'
    change back d z Sᶜ.card S=_; rw [eq,back]; congr 2; apply sum_congr rfl; intro i im
    dsimp only [P]; rw [card _ _ im,eq]; rfl
  have forced (f : Finset I → ℚ) (atTop : f univ=z) (obs : degree f=d) : f=P := by
    funext S; induction k : Sᶜ.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      by_cases e : Sᶜ=∅
      · have u : S=univ := compl_eq_bot.mp e
        rwa [u,top]
      · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        rw [recurrence _ (nonempty_iff_ne_empty.mpr e)]
        apply (eq_div_iff (by exact_mod_cast pos.ne')).2
        have same i (im : i ∈ Sᶜ) : f (insert i S)=P (insert i S) :=
          ih _ (by rw [card _ _ im]; omega) _ rfl
        rw [←sum_congr rfl same]; have v := congrFun obs S; simp [degree,sum_sub_distrib] at v
        linear_combination -v
  refine ⟨forced,⟨?_,?_⟩,?_⟩
  · rintro ⟨f,b,_,t,h⟩; exact ⟨by rw [←h]; simp [degree],forced _ t h ▸ b⟩
  · rintro ⟨dt,bb⟩; have eq : degree P=d := by
      funext S; by_cases e : Sᶜ=∅
      · have u : S=univ := compl_eq_bot.mp e
        simp [u,degree,dt]
      · have ne := nonempty_iff_ne_empty.mpr e
        have h := (eq_div_iff (by exact_mod_cast (card_pos.mpr ne).ne')).1 (recurrence S ne)
        simp [degree,sum_sub_distrib]; linear_combination -h
    refine ⟨P,bb,?_,top,eq⟩; intro S i; by_cases im : i ∈ S; · simp [insert_eq_of_mem im]
    rcases bb S with v|v
    · rw [v]; rcases bb (insert i S) with e|e <;> rw [e]; norm_num
    · have bound j (_ : j ∈ Sᶜ) : 0≤P S-P (insert j S) := by
        rw [v]; rcases bb (insert j S) with e|e <;> rw [e] <;> norm_num
      have sum : (∑ j ∈ Sᶜ,(P S-P (insert j S)))=0 := le_antisymm (by
        have h := non S; rw [←eq] at h
        simpa only [degree,←Finset.sum_neg_distrib,neg_sub] using neg_nonpos.mpr h)
        (sum_nonneg bound)
      exact le_of_eq (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg bound).1 sum i (mem_compl.mpr im)))
  · intro f g bf bg ef eg ne
    let shifted := fun S => g S+(f univ-g univ)
    have es : degree shifted=d := by rw [←eg]; funext S; simp [degree,shifted]
    have same S : f S=g S+(f univ-g univ) := by
      have go (S : Finset I) : f S=shifted S := by
        induction k : Sᶜ.card using Nat.strong_induction_on generalizing S with
        | ind k ih =>
          by_cases e : Sᶜ=∅
          · have u : S=univ := compl_eq_bot.mp e
            simp [u,shifted]
          · have hd := (congrFun ef S).trans (congrFun es S).symm
            simp only [degree,sum_sub_distrib,sum_const,nsmul_eq_mul] at hd
            have c := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
            have sv j (m : j ∈ Sᶜ) : f (insert j S)=shifted (insert j S) :=
              ih _ (by rw [card _ _ m]; omega) _ rfl
            rw [sum_congr rfl sv] at hd; have p : (Sᶜ.card:ℚ)≠0 := by exact_mod_cast c.ne'
            exact mul_left_cancel₀ p (by linarith)
      exact go S
    rcases bf univ with l|l <;> rcases bg univ with r|r <;> simp only [l,r] at same
    all_goals first | exact (ne (funext (fun S => by simpa using same S))).elim | grind

end UpDegree
