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
`rotateTour l x` rotates a tour at the first occurrence of the new root `x`, drops the
old root's copy at the seam, and appends `x` at the end. If `x` does not occur in `l` (and
`l` does not start with `x`), the construction still returns a list, `l.tail ++ [x]`, which
is not a rerooted tour.

## Main results

This module defines the rotation operation and proves its list-level facts. If `x` occurs
in `l`, the rotated list starts at `x` (`rotateTour_head`) and keeps the length of `l`
(`rotateTour_length`). If `l` starts and ends at the same vertex, the rotated list ends at
`x` (`rotateTour_getLast`), with or without membership. Membership is characterized
exactly (`mem_rotateTour`). For a closed `l` in which `x` occurs, rotation permutes the
consecutive pairs, that is, the arc multiset (`perm_consecutivePairs_rotateTour`); the
consecutive pairs of `Tree.tour t` are `Tree.arcTour t` by `Tree.arcTour_eq_zip`. Two
tours are rerooted and spliced by `ettLink`: if `x` occurs in the first tour, the result
starts at `x` (`ettLink_head`), and if moreover `y` occurs in the second, its length is the
summed length plus one (`ettLink_length`).

The structural correctness theorem (the rotated list is the tour of a valid rerooted tree
rooted at the new root, with the same vertices and edges) is not proved here.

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

/-- **Rerooting rotation of a tour.** For a list `l` and a vertex `x`: if `l` starts with
`x`, the rotation is `l` itself. Otherwise, with `i = l.idxOf x` the position of the first
occurrence of `x` in `l` (`i = l.length` if `x` does not occur), it is the entries of `l` from
position `i` on, then the entries at positions `1, …, i - 1`, then `x`. When `x` occurs in a
closed tour, this starts and ends the tour at `x`; when `x` does not occur in a list that
does not start with `x`, the result is `l.tail ++ [x]`. -/
def rotateTour [DecidableEq V] (l : List V) (x : V) : List V :=
  if l.head? = some x then l
  else l.drop (l.idxOf x) ++ (l.take (l.idxOf x)).tail ++ [x]

/-- Rotating a tour at its head vertex leaves the tour unchanged. -/
theorem rotateTour_of_head_eq [DecidableEq V] {l : List V} {x : V}
    (h : l.head? = some x) : rotateTour l x = l := by
  unfold rotateTour
  rw [ite_eq_left h]

private theorem rotateTour_of_head_ne [DecidableEq V] {l : List V} {x : V}
    (h : ¬l.head? = some x) :
    rotateTour l x = l.drop (l.idxOf x) ++ (l.take (l.idxOf x)).tail ++ [x] := by
  unfold rotateTour
  rw [ite_eq_right h]

private theorem head?_drop_idxOf [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l) :
    (l.drop (l.idxOf x)).head? = some x := by
  rw [List.head?_drop]
  exact List.getElem?_eq_some_iff.mpr
    ⟨List.idxOf_lt_length_of_mem hx, List.getElem_idxOf _⟩

private theorem idxOf_pos [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l)
    (h : ¬l.head? = some x) : 0 < l.idxOf x := by
  cases l with
  | nil => simp at hx
  | cons a as =>
    have hne : a ≠ x := fun hax => h (by simp [hax])
    rw [List.idxOf_cons_ne _ hne]
    exact Nat.succ_pos _

/-- If `x` occurs in `l`, the rotated tour starts at `x`. -/
theorem rotateTour_head [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l) :
    (rotateTour l x).head? = some x := by
  by_cases h : l.head? = some x
  · rw [rotateTour_of_head_eq h]
    exact h
  · rw [rotateTour_of_head_ne h, List.head?_append, List.head?_append, head?_drop_idxOf hx]
    rfl

/-- If `l` starts and ends at the same vertex (`l.head? = l.getLast?`), the rotated tour
ends at `x`. No membership hypothesis is needed. -/
theorem rotateTour_getLast [DecidableEq V] {l : List V} {x : V}
    (hends : l.head? = l.getLast?) :
    (rotateTour l x).getLast? = some x := by
  by_cases h : l.head? = some x
  · rw [rotateTour_of_head_eq h]
    rw [h] at hends
    exact hends.symm
  · rw [rotateTour_of_head_ne h]
    exact List.getLast?_concat

/-- If `x` occurs in `l`, rotation at `x` preserves the length of `l`. -/
theorem rotateTour_length [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l) :
    (rotateTour l x).length = l.length := by
  by_cases h : l.head? = some x
  · rw [rotateTour_of_head_eq h]
  · rw [rotateTour_of_head_ne h]
    have hlt := List.idxOf_lt_length_of_mem hx
    have hpos := idxOf_pos hx h
    simp only [List.length_append, List.length_drop, List.length_take,
      List.length_tail, List.length_cons, List.length_nil]
    omega

/-- Membership in a rotated tour is membership in the tail of the original
list, or being the new root. -/
theorem mem_rotateTour [DecidableEq V] {l : List V} {x y : V} :
    y ∈ rotateTour l x ↔ y ∈ l.tail ∨ y = x := by
  by_cases hhead : l.head? = some x
  · rw [rotateTour_of_head_eq hhead]
    cases l with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.mem_cons, List.tail_cons]
      exact or_comm
  · rw [rotateTour_of_head_ne hhead]
    cases l with
    | nil => simp
    | cons a as =>
      have hne : a ≠ x := fun hax => hhead (by simp [hax])
      rw [List.idxOf_cons_ne _ hne, List.take_succ_cons, List.drop_succ_cons]
      simp only [List.tail_cons, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hdrop | htake) | rfl)
        · exact Or.inl (List.drop_subset _ _ hdrop)
        · exact Or.inl (List.take_subset _ _ htake)
        · exact Or.inr rfl
      · rintro (hmem | rfl)
        · rw [← List.take_append_drop (as.idxOf x) as, List.mem_append] at hmem
          rcases hmem with htake | hdrop
          · exact Or.inl (Or.inr htake)
          · exact Or.inl (Or.inl hdrop)
        · exact Or.inr rfl

/-- Rotating a closed tour at a member permutes its consecutive pairs. -/
theorem perm_consecutivePairs_rotateTour [DecidableEq V] {l : List V} {x : V}
    (hclosed : l.head? = l.getLast?) (hx : x ∈ l) :
    (rotateTour l x).consecutivePairs.Perm l.consecutivePairs := by
  have hcons : ∀ {h : V} {t : List V} {t0 : V},
      t.head? = some t0 → (h :: t).consecutivePairs = (h, t0) :: t.consecutivePairs := by
    intro h t t0 ht
    cases t with
    | nil => cases ht
    | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq] at ht
      subst ht
      rfl
  have happ : ∀ {A B : List V} {a b : V},
      A.getLast? = some a → B.head? = some b →
      (A ++ B).consecutivePairs = A.consecutivePairs ++ [(a, b)] ++ B.consecutivePairs := by
    intro A B a b ha hb
    induction A with
    | nil => cases ha
    | cons hd tl ih =>
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at ha
        subst ha
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        cases B with
        | nil => cases hb
        | cons bhd btl =>
          simp only [List.head?_cons, Option.some.injEq] at hb
          subst hb
          rfl
      | cons hd2 tl2 =>
        have ha' : (hd2 :: tl2).getLast? = some a := by
          rw [List.getLast?_cons_cons] at ha
          exact ha
        have hhead : ((hd2 :: tl2) ++ B).head? = some hd2 := by simp
        have ih' := ih ha'
        have h1 : ((hd :: hd2 :: tl2) ++ B).consecutivePairs
            = (hd, hd2) :: ((hd2 :: tl2) ++ B).consecutivePairs := by
          have heq : (hd :: hd2 :: tl2) ++ B
              = hd :: ((hd2 :: tl2) ++ B) := rfl
          rw [heq]
          exact hcons hhead
        have h2 : (hd :: hd2 :: tl2).consecutivePairs
            = (hd, hd2) :: (hd2 :: tl2).consecutivePairs := hcons (by simp)
        rw [h1, ih', h2]
        simp
  have hcp_single : ∀ {a : V}, [a].consecutivePairs = [] := fun {a} => rfl
  have hcp_nil : ([] : List V).consecutivePairs = [] := rfl
  by_cases h : l.head? = some x
  · rw [rotateTour_of_head_eq h]
  · rw [rotateTour_of_head_ne h]
    have hlt := List.idxOf_lt_length_of_mem hx
    have hpos := idxOf_pos hx h
    have hdrop := head?_drop_idxOf hx
    cases l with
    | nil => simp at hx
    | cons hd tl =>
      have hhead_some : (hd :: tl).head? = some hd := rfl
      have hlast_some : (hd :: tl).getLast? = some hd := by
        rw [← hclosed]
        exact hhead_some
      have hAhead : ((hd :: tl).take
          ((hd :: tl).idxOf x)).head?
          = (hd :: tl).head? := by
        rw [List.head?_take]
        rw [ite_eq_right (Nat.ne_of_gt hpos)]
      have hBlast : ((hd :: tl).drop
          ((hd :: tl).idxOf x)).getLast?
          = (hd :: tl).getLast? := by
        rw [List.getLast?_drop]
        rw [ite_eq_right (Nat.not_le_of_gt hlt)]
      rw [hhead_some] at hAhead
      rw [hlast_some] at hBlast
      have hAB : (hd :: tl).take
          ((hd :: tl).idxOf x) ++
          (hd :: tl).drop
          ((hd :: tl).idxOf x)
          = hd :: tl :=
        List.take_append_drop _ _
      have hTake_eq : (hd :: tl).take
          ((hd :: tl).idxOf x)
          = hd :: ((hd :: tl).take
          ((hd :: tl).idxOf x)).tail :=
        List.eq_cons_of_mem_head? (by simp [hAhead])
      obtain ⟨p, hp⟩ : ∃ p, ((hd :: tl).take
          ((hd :: tl).idxOf x)).getLast?
          = some p := by
        cases hc : ((hd :: tl).take
            ((hd :: tl).idxOf x)).getLast?
          with
        | none =>
          have hnil : (hd :: tl).take
              ((hd :: tl).idxOf x) = [] := by
            rw [List.getLast?_eq_none_iff] at hc
            exact hc
          rw [hnil] at hAhead
          simp at hAhead
        | some v => exact ⟨v, rfl⟩
      have hcp_l : (hd :: tl).consecutivePairs
          = ((hd :: tl).take
            ((hd :: tl).idxOf x)).consecutivePairs
            ++ [(p, x)] ++ ((hd :: tl).drop
            ((hd :: tl).idxOf x)).consecutivePairs := by
        have htmp := happ hp hdrop
        rw [hAB] at htmp
        exact htmp
      set T := (hd :: tl).take
        ((hd :: tl).idxOf x) with hTdef
      set D := (hd :: tl).drop
        ((hd :: tl).idxOf x) with hDdef
      set T' := T.tail with hT'def
      by_cases hT : T' = []
      · have hTake_single : T = [hd] := by
          rw [hTake_eq, hT]
        rw [hTake_single] at hp
        simp at hp
        have hp_eq : p = hd := hp.symm
        subst hp_eq
        have hcp_take : T.consecutivePairs = [] := by
          rw [hTake_single]
          exact hcp_single
        have hRotEq : D ++ T' ++ [x] = D ++ [x] := by
          rw [hT]
          simp
        rw [hRotEq]
        have hSingHead : ([x] : List V).head? = some x := by simp
        have hcp_rot := happ hBlast hSingHead
        rw [hcp_single] at hcp_rot
        simp only [List.append_nil] at hcp_rot
        rw [hcp_rot, hcp_l, hcp_take]
        simp only [List.nil_append]
        exact List.perm_append_comm
      · obtain ⟨s, hs⟩ : ∃ s, T'.head? = some s := by
          cases hc : T'.head? with
          | none =>
            have hnil : T' = [] := by
              rw [List.head?_eq_none_iff] at hc
              exact hc
            exact absurd hnil hT
          | some v => exact ⟨v, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, T'.getLast? = some q := by
          cases hc : T'.getLast? with
          | none =>
            have hnil : T' = [] := by
              rw [List.getLast?_eq_none_iff] at hc
              exact hc
            exact absurd hnil hT
          | some v => exact ⟨v, rfl⟩
        have hLastEq : T.getLast? = T'.getLast? := by
          rw [hTake_eq]
          exact List.getLast?_cons_of_ne_nil hT
        rw [hp, hq] at hLastEq
        have hpq : p = q := by simpa using hLastEq
        have hqp : q = p := hpq.symm
        subst hqp
        have hcp_T : T.consecutivePairs = (hd, s) :: T'.consecutivePairs := by
          rw [hTake_eq]
          exact hcons hs
        have hHeadTX : (T' ++ [x]).head? = some s := by
          simp [List.head?_append, hs]
        have hSingHead : ([x] : List V).head? = some x := by simp
        have hcp_TX := happ hq hSingHead
        rw [hcp_single] at hcp_TX
        simp only [List.append_nil] at hcp_TX
        have hcp_rot := happ hBlast hHeadTX
        have hRotAssoc : D ++ T' ++ [x] = D ++ (T' ++ [x]) := by
          simp [List.append_assoc]
        rw [hRotAssoc, hcp_rot, hcp_TX, hcp_l, hcp_T]
        have hConsEq : ((hd, s) :: T'.consecutivePairs) = [(hd, s)] ++ T'.consecutivePairs :=
          rfl
        rw [hConsEq]
        simp only [List.append_assoc]
        have hM : ([(hd, s)] ++ T'.consecutivePairs ++ [(q, x)]) ++ D.consecutivePairs
            = [(hd, s)] ++ (T'.consecutivePairs ++ ([(q, x)] ++ D.consecutivePairs)) := by
          simp [List.append_assoc]
        rw [← hM]
        exact List.perm_append_comm

/-- **Linking two tours at attach vertices.** The rotation of `tour₁` at `x`, then the
rotation of `tour₂` at `y`, then `x` (`Tree.spliceLink` of the two rotations at `x`). This is
a list construction only; no forest-validity statement is made about the result. -/
def ettLink [DecidableEq V] (tour₁ : List V) (x : V) (tour₂ : List V) (y : V) :
    List V :=
  Tree.spliceLink (rotateTour tour₁ x) (rotateTour tour₂ y) x

/-- If `x` occurs in `tour₁` and `y` occurs in `tour₂`, the linked tour has length
`tour₁.length + tour₂.length + 1`. -/
theorem ettLink_length [DecidableEq V] {tour₁ tour₂ : List V} {x y : V}
    (hx : x ∈ tour₁) (hy : y ∈ tour₂) :
    (ettLink tour₁ x tour₂ y).length = tour₁.length + tour₂.length + 1 := by
  unfold ettLink Tree.spliceLink
  simp only [List.length_append, List.length_cons, List.length_nil,
    rotateTour_length hx, rotateTour_length hy]

/-- If `x` occurs in `tour₁`, the linked tour starts at `x`. -/
theorem ettLink_head [DecidableEq V] {tour₁ tour₂ : List V} {x y : V}
    (hx : x ∈ tour₁) :
    (ettLink tour₁ x tour₂ y).head? = some x := by
  unfold ettLink Tree.spliceLink
  simp [List.head?_append, rotateTour_head hx]

end EulerTourTree

end Cslib.Algorithms.Lean
