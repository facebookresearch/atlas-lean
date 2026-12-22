/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # An extra seat in a fixed-priority allocation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExtraSeatChain
open Finset

/-- **Valid priority draft.** A list pairs each arriving person's strict score on seats
with its actual pick. Each pick must be present and maximize that person's score on the
remaining menu; it then disappears. The final menu is part of the record. The empty draft
requires initial and final menus to be equal. The theorem below assumes scores have no
seat ties, so the choices are unambiguous.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, discusses selecting from
a pool of distinct players. The deterministic strict-score draft is defined here. -/
def Valid {I : Type*} [DecidableEq I] : Finset I → List ((I → ℝ) × I) → Finset I → Prop
  | S,[], T => S=T
  | S, (u, a)::xs, T => a ∈ S ∧ (∀ b ∈ S, u b ≤ u a) ∧ Valid (S.erase a) xs T

/-- **Propagating one extra seat.** Given the picks of an original draft, offer the extra
seat $e$ as well. If the next person prefers $e$ to the original pick $a$, record $e$ in
place of $a$ and carry $a$ forward as the new extra seat. Otherwise record the original
pick and carry $e$ forward. Return the full new record together with the last extra seat.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, supplies a sequential
selection setting. The extra-seat recursion is defined here. -/
def relay {I : Type*} (e : I) : List ((I → ℝ) × I) → List ((I → ℝ) × I) × I
  | [] => ([], e)
  | (u, a)::xs =>
    let swap := u a < u e
    let rest := relay (if swap then a else e) xs
    ((u, if swap then e else a)::rest.1, rest.2)

/-- **Exact allocation after expanding the menu by one seat.** Assume every person has
strict scores, the original draft is valid, and the added seat was absent initially.
The relay record is the unique valid expanded run in the same order. Its leftover menu is
the old leftover menu plus the last extra seat, which was not already there. Preferences
may differ between people. A changed pick is strictly better than the person's original
one, even if the original extra seat was taken several turns earlier. There is no claim
that every participant changes its pick.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, describes selecting a
roster in turns. The fixed-priority expansion theorem is proved here. -/
theorem expansion {I : Type*} [DecidableEq I] (S T : Finset I) (xs : List ((I → ℝ) × I))
    (valid : Valid S xs T) (strict : ∀ p ∈ xs, Function.Injective p.1) (e : I) (extra : e ∉ S) :
    let ans := relay e xs
    ans.2 ∉ T ∧ Valid (insert e S) ans.1 (insert ans.2 T) ∧
      List.Forall₂ (fun p q : (I → ℝ) × I => p.1=q.1 ∧ (p.2=q.2 ∨ p.1 p.2 < p.1 q.2)) xs ans.1 ∧
      ∀ ys U, ys.map Prod.fst=xs.map Prod.fst → Valid (insert e S) ys U →
        ys=ans.1 ∧ U=insert ans.2 T := by
  induction xs generalizing S e with
  | nil =>
    change S=T at valid; subst T; refine ⟨extra, rfl,.nil, ?_⟩
    intro ys U eq h; cases ys with
    | nil => exact ⟨rfl, h.symm⟩
    | cons => simp at eq
  | cons p xs ih =>
    obtain ⟨u, a⟩ := p; obtain ⟨am, best, tail⟩ := valid
    have tailStrict : ∀ p ∈ xs, Function.Injective p.1 := fun p h => strict _ (by simp [h])
    have ui := strict (u, a) (by simp); change Function.Injective u at ui
    let t := if u a < u e then e else a; let v := if u a < u e then a else e
    have tm : t ∈ insert e S := by dsimp [t]; split_ifs <;> simp [am]
    have top b (bm : b ∈ insert e S) : u b ≤ u t := by
      rcases mem_insert.mp bm with rfl|h <;> dsimp [t] <;> split_ifs with lt
      · rfl
      · exact le_of_not_gt lt
      · exact (best _ h).trans lt.le
      · exact best _ h
    have ne : a ≠ e := fun eq => extra (eq ▸ am)
    have same : (insert e S).erase t=insert v (S.erase a) := by
      ext b; dsimp [t, v]; split_ifs <;> simp only [mem_insert, mem_erase] <;> grind
    have fresh : v ∉ S.erase a := by dsimp [v]; split_ifs <;> simp [extra]
    obtain ⟨absent, run, order, uniq⟩ := ih _ tail tailStrict v fresh
    change _ ∧ Valid (insert e S) ((u, t)::(relay v xs).1) _ ∧ _ ∧ _
    refine ⟨absent,⟨tm, top, same ▸ run⟩,.cons ⟨rfl, ?_⟩ order, ?_⟩
    · dsimp [t]; split_ifs with lt
      · exact Or.inr lt
      · exact Or.inl rfl
    · intro ys U eq h; cases ys with
      | nil => simp at eq
      | cons q ys =>
        obtain ⟨s, b⟩ := q; obtain ⟨su, rest⟩ := List.cons.inj eq; change s=u at su; subst s
        obtain ⟨bm, high, yr⟩ := h; have eqb := ui (le_antisymm (top b bm) (high t tm)); subst b
        rw [same] at yr; obtain ⟨rfl, rfl⟩ := uniq ys U rest yr; exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.ExtraSeatChain
