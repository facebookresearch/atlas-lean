/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree

/-!
# Sequence-level rerooting of Euler tours

Rerooting of Euler-tour trees at the sequence level, following Tarjan 1997
(Dynamic trees as search trees via Euler tours) and Henzinger–King 1995/1999.
`rotateTour` rotates a tour at the first occurrence of the new root, drops the
old root's copy at the seam, and appends the new root at the end.

## Main results

This module defines the rotation operation and proves its list-level facts: the
rotated list starts (`rotateTour_head`) and ends (`rotateTour_getLast`) at the
new root, keeps the same length (`rotateTour_length`), and retains every entry
except possibly the head occurrence (`rotateTour_mem`).

The structural correctness theorem (the rotated list is the tour of a valid
retree rooted at the new root, with the same vertices and edges) is the goal of
this module family and comes in a later part.

## Cost model

Tours are plain lists here, so rotation is linear in this representation, not
the logarithmic bound of a balanced sequence.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

namespace EulerTourTree

variable {V : Type u}

/-- Rotation of an Euler tour so that it starts and ends at a new root. -/
def rotateTour [DecidableEq V] (l : List V) (x : V) : List V :=
  if l.head? = some x then l
  else
    let i := l.findIdx (fun v => decide (v = x))
    l.drop i ++ (l.take i).tail ++ [x]

/-- Rotating a tour at its head vertex leaves the tour unchanged. -/
theorem rotateTour_of_head_eq [DecidableEq V] {l : List V} {x : V}
    (h : l.head? = some x) : rotateTour l x = l := by
  unfold rotateTour
  rw [ite_eq_left h]

/-- The rotated tour starts at the new root. -/
theorem rotateTour_head [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l) :
    (rotateTour l x).head? = some x := by
  unfold rotateTour
  by_cases h : l.head? = some x
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    show ((l.drop (l.findIdx (fun v => decide (v = x))) ++
      (l.take (l.findIdx (fun v => decide (v = x)))).tail) ++ [x]).head? =
      some x
    have hmem : ∃ v, v ∈ l ∧ (fun v => decide (v = x)) v = true :=
      ⟨x, hx, by simp⟩
    have hlt : l.findIdx (fun v => decide (v = x)) < l.length :=
      List.findIdx_lt_length.mpr hmem
    have hfind := List.findIdx_getElem
      (p := (fun v => decide (v = x))) (xs := l) (w := hlt)
    have hval := of_decide_eq_true hfind
    have hdrop : (l.drop (l.findIdx (fun v => decide (v = x)))).head? =
        some x := by
      rw [List.head?_drop]
      exact List.getElem?_eq_some_iff.mpr ⟨hlt, hval⟩
    have hor : ∀ (o : Option V), (some x).or o = some x := fun o => rfl
    rw [List.head?_append, List.head?_append, hdrop, hor, hor]

/-- The rotated tour ends at the new root if the input starts and ends together. -/
theorem rotateTour_getLast [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l)
    (hends : l.head? = l.getLast?) :
    (rotateTour l x).getLast? = some x := by
  have _mem := hx
  unfold rotateTour
  by_cases h : l.head? = some x
  · rw [ite_eq_left h]
    rw [h] at hends
    exact hends.symm
  · rw [ite_eq_right h]
    show ((l.drop (l.findIdx (fun v => decide (v = x))) ++
      (l.take (l.findIdx (fun v => decide (v = x)))).tail) ++ [x]).getLast? =
      some x
    exact List.getLast?_concat

/-- Rotation of a tour containing the new root preserves its length. -/
theorem rotateTour_length [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l) :
    (rotateTour l x).length = l.length := by
  unfold rotateTour
  by_cases h : l.head? = some x
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    show ((l.drop (l.findIdx (fun v => decide (v = x))) ++
      (l.take (l.findIdx (fun v => decide (v = x)))).tail) ++ [x]).length =
      l.length
    have hmem : ∃ v, v ∈ l ∧ (fun v => decide (v = x)) v = true :=
      ⟨x, hx, by simp⟩
    have hlt : l.findIdx (fun v => decide (v = x)) < l.length :=
      List.findIdx_lt_length.mpr hmem
    have hpos : 0 < l.findIdx (fun v => decide (v = x)) := by
      cases l with
      | nil => simp at hx
      | cons a as =>
        rw [List.findIdx_cons]
        by_cases hp : (fun v => decide (v = x)) a = true
        · exfalso
          apply h
          have hax : a = x := of_decide_eq_true hp
          simp [hax]
        · rw [ite_eq_right hp]
          omega
    simp only [List.length_append, List.length_drop, List.length_take,
      List.length_tail, List.length_cons, List.length_nil]
    omega

/-- Every entry except possibly the head occurrence survives rotation. -/
theorem rotateTour_mem [DecidableEq V] {l : List V} {x y : V} (hy : y ∈ l)
    (h : some y ≠ l.head? ∨ y = x) : y ∈ rotateTour l x := by
  unfold rotateTour
  by_cases hhead : l.head? = some x
  · rw [ite_eq_left hhead]
    exact hy
  · rw [ite_eq_right hhead]
    show y ∈ ((l.drop (l.findIdx (fun v => decide (v = x))) ++
      (l.take (l.findIdx (fun v => decide (v = x)))).tail) ++ [x])
    rcases h with hne | rfl
    · cases l with
      | nil => simp at hy
      | cons a as =>
        have hya : y ≠ a := fun hcon => hne (by simp [hcon])
        have hmem : y ∈ (a :: as).take
            (List.findIdx (fun v => decide (v = x)) (a :: as)) ++
            (a :: as).drop
            (List.findIdx (fun v => decide (v = x)) (a :: as)) := by
          rw [List.take_append_drop]
          exact hy
        rcases List.mem_append.mp hmem with htake | hdrop
        · have htail : y ∈ ((a :: as).take
              (List.findIdx (fun v => decide (v = x)) (a :: as))).tail := by
            revert htake
            cases hn : List.findIdx (fun v => decide (v = x)) (a :: as) with
            | zero =>
              intro htake
              simp at htake
            | succ n =>
              intro htake
              simp only [List.take_succ_cons] at htake ⊢
              exact List.mem_of_ne_of_mem hya htake
          simp only [List.mem_append]
          exact Or.inl (Or.inr htail)
        · simp only [List.mem_append]
          exact Or.inl (Or.inl hdrop)
    · simp only [List.mem_append]
      exact Or.inr (by simp)

end EulerTourTree

end Cslib.Algorithms.Lean
