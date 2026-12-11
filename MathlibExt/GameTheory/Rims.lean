/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BoutonNim
public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Bitwise

/-! # Rims and Nim in heap coordinates -/

@[expose] public section

namespace MathlibExt.GameTheory.Rims

open Finset MetaMathlibExt.SpragueGrundy

-- The second surviving pile, when nonempty, is recorded at the end of the list.
private def replaceHeap (p : List ℕ) (i : Fin p.length) (u v : ℕ) : List ℕ :=
  if v = 0 then p.set i u else p.set i u ++ [v]

private def options (split : Bool) (p : List ℕ) : Finset (List ℕ) :=
  univ.biUnion fun i : Fin p.length =>
    ((range (p.get i) ×ˢ range (p.get i)).filter fun uv =>
      uv.1 + uv.2 < p.get i ∧ (uv.2 = 0 ∨ split = true)).image
        fun uv => replaceHeap p i uv.1 uv.2

private theorem mem_options {b : Bool} {p q : List ℕ} : q ∈ options b p ↔
    ∃ i : Fin p.length, ∃ u v, u + v < p.get i ∧ (v = 0 ∨ b = true) ∧ replaceHeap p i u v = q := by
  simp only [options, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, mem_product,
    mem_range, Prod.exists]
  constructor
  · rintro ⟨i, u, v, ⟨_, h, hb⟩, rfl⟩; exact ⟨i, u, v, h, hb, rfl⟩
  · rintro ⟨i, u, v, h, hb, rfl⟩; exact ⟨i, u, v, ⟨⟨by omega, by omega⟩, h, hb⟩, rfl⟩

private theorem decreases {p q : List ℕ} {b} (h : q ∈ options b p) : q.sum < p.sum := by
  obtain ⟨i, u, v, hs, _, rfl⟩ := mem_options.mp h
  have hsum := List.sum_set p i (p.get i)
  rw [List.get_eq_getElem, List.set_getElem_self] at hsum
  simp only [i.isLt, ite_true, List.get_eq_getElem] at hsum hs
  by_cases hv : v = 0 <;> simp [replaceHeap, hv, List.sum_set, i.isLt] <;> omega

/-- **Nim and Rims in heap coordinates.** A position lists the sizes of the groups of uncovered
dots separated by the loops in Rims. A move removes at least one dot from one group; its remaining
dots may be divided into two groups. With splitting disabled this is Nim. Empty piles are inert,
and a player without a move loses.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.1.13 and the discussion preceding Theorem
1.1.14, pp. 18–19, interpret planar Rims as decreasing a heap and optionally splitting its
remainder. The list update, split flag and treatment of zero piles are conventions defined
here; no planar realization theorem is formalized here. -/
@[no_expose] def heapGame (split : Bool) (start : List ℕ) : ImpartialGame where
  Pos := List ℕ
  eqDec := inferInstance
  moves := options split
  start := start
  rank := List.sum
  rank_lt := fun _ _ h => decreases h

private theorem xor_le_sum (u v : ℕ) : u ^^^ v ≤ u + v := by
  by_cases h : u + v = 0
  · have : u = 0 := by omega
    simp [this]
  have ih := xor_le_sum (u / 2) (v / 2)
  have hd := Nat.shiftRight_xor_distrib (a := u) (b := v) (i := 1)
  simp only [Nat.shiftRight_one] at hd
  have hm := Nat.xor_mod_two_eq (m := u) (n := v)
  omega
termination_by u + v

private theorem fold_cons (x : ℕ) (p : List ℕ) :
    (x :: p).foldl Nat.xor 0 = x ^^^ p.foldl Nat.xor 0 := by
  let : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
  calc
    _ = p.foldl Nat.xor (Nat.xor (Nat.xor x 0) 0) := by simp [Nat.xor_eq]
    _ = Nat.xor (Nat.xor x 0) (p.foldl Nat.xor 0) := List.foldl_assoc
    _ = _ := by simp [Nat.xor_eq]

-- Splitting a heap has the same effect on the nim-sum as replacing it by the xor of its parts.
private theorem fold_split (p : List ℕ) (i : Fin p.length) (u v : ℕ) :
    (replaceHeap p i u v).foldl Nat.xor 0 = (p.set i (u ^^^ v)).foldl Nat.xor 0 := by
  by_cases hv : v = 0
  · simp [replaceHeap, hv]
  simp only [replaceHeap, hv, ite_false, List.foldl_append, List.foldl_cons, List.foldl_nil]
  induction p with
  | nil => exact Fin.elim0 i
  | cons x p ih =>
    cases i using Fin.cases with
    | zero =>
      change (List.foldl Nat.xor 0 (u :: p) ^^^ v) = List.foldl Nat.xor 0 ((u ^^^ v) :: p)
      simp only [fold_cons, Nat.xor_assoc]
      rw [Nat.xor_comm (p.foldl Nat.xor 0) v]
    | succ i =>
      simp only [Fin.val_succ, List.set_cons_succ, fold_cons, Nat.xor_eq, Nat.xor_assoc]
      exact congrArg (fun a => x ^^^ a) (ih i)

private theorem isP_iff_xor_zero (b : Bool) (s p : List ℕ) :
    IsP (heapGame b s) p ↔ p.foldl Nat.xor 0 = 0 := by
  rw [isP_iff (heapGame b s) p]
  change (∀ q ∈ options b p, ¬ IsP (heapGame b s) q) ↔ _
  constructor
  · intro hp
    by_contra hn
    obtain ⟨i, u, hu, hzero⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions p).2 hn
    have hq : p.set i u ∈ options b p := mem_options.mpr ⟨i, u, 0, by simpa using hu,
      Or.inl rfl, by simp [replaceHeap]⟩
    exact hp _ hq ((isP_iff_xor_zero b s _).mpr hzero)
  · intro hz q hq hP
    have hzero := (isP_iff_xor_zero b s q).mp hP
    obtain ⟨i, u, v, huv, _, rfl⟩ := mem_options.mp hq
    rw [fold_split] at hzero
    exact (MetaMathlibExt.BoutonNim.bouton_nim_p_positions p).1 hz i _
      ((xor_le_sum u v).trans_lt huv) hzero
termination_by p.sum
decreasing_by all_goals apply decreases hq

/-- **Rims and Nim have the same losing and winning positions.** On any finite list of pile
sizes, allowing the remaining chips of the chosen pile to split into two piles after a positive
removal leaves the normal-play outcome unchanged. Thus the previous player wins from exactly
the same positions in both games, and so does the next player.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 1.1.14, p. 19, states that Nim and Rims have the
same normal-play outcomes. Its realization on arbitrary finite lists in the stated heap
model, including zero-sized entries, is proved here. -/
theorem rims_iff_nim (p : List ℕ) :
    IsP (heapGame true p) (heapGame true p).start ↔
      IsP (heapGame false p) (heapGame false p).start :=
  (isP_iff_xor_zero true p p).trans (isP_iff_xor_zero false p p).symm

/-- **Nim-sum test for Rims.** In heap coordinates, a Rims position is losing for the player to
move exactly when the bitwise exclusive or of its pile sizes is zero, including the empty list.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, The proof of Theorem 1.1.14, p. 19, uses exactly the
zero nim-sum criterion. The fold over a finite list, with inert zero entries and the
empty-list boundary, is verified here. -/
theorem rims_isP_iff (p : List ℕ) : IsP (heapGame true p) (heapGame true p).start ↔
    p.foldl Nat.xor 0 = 0 := isP_iff_xor_zero true p p

end MathlibExt.GameTheory.Rims
