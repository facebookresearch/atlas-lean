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
rotated list starts (`rotateTour_head`) at the new root, and ends there
(`rotateTour_getLast`) for closed inputs; it keeps the same length
(`rotateTour_length`), with membership characterized exactly (`mem_rotateTour`).
Rotation permutes the consecutive pairs — the edge multiset — of a closed tour
(`perm_consecutivePairs_rotateTour`); consecutive pairs of a tour are its arc
sequence (`consecutivePairs_tour`). Two rerooted tours are spliced by `ettLink`
(`ettLink_length`, `ettLink_head`).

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

/-- Rotation of an Euler tour to start at a new root; ends there for closed inputs. -/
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
    change ((l.drop (l.findIdx (fun v => decide (v = x))) ++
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
    change ((l.drop (l.findIdx (fun v => decide (v = x))) ++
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
    change ((l.drop (l.findIdx (fun v => decide (v = x))) ++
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

/-- Membership in a rotated tour is membership in the tail of the original
list, or being the new root. -/
theorem mem_rotateTour [DecidableEq V] {l : List V} {x y : V} :
    y ∈ rotateTour l x ↔ y ∈ l.tail ∨ y = x := by
  unfold rotateTour
  by_cases hhead : l.head? = some x
  · rw [ite_eq_left hhead]
    cases l with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.mem_cons, List.tail_cons]
      exact or_comm
  · rw [ite_eq_right hhead]
    cases l with
    | nil => simp
    | cons a as =>
      have hax : (fun v => decide (v = x)) a ≠ true := by
        simp only [List.head?_cons, Option.some.injEq] at hhead
        intro hp
        apply hhead
        exact of_decide_eq_true hp
      change y ∈ (List.drop (List.findIdx (fun v => decide (v = x)) (a :: as)) (a :: as) ++
          (List.take (List.findIdx (fun v => decide (v = x)) (a :: as)) (a :: as)).tail ++
          [x]) ↔ y ∈ (a :: as).tail ∨ y = x
      rw [List.findIdx_cons, ite_eq_right hax, List.take_succ_cons,
        List.drop_succ_cons]
      simp only [List.tail_cons]
      constructor
      · intro hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (hdrop | htake) | rfl
        · exact Or.inl (List.drop_subset _ _ hdrop)
        · exact Or.inl (List.take_subset _ _ htake)
        · exact Or.inr rfl
      · rintro (hmem | rfl)
        · have hmem' : y ∈ List.take
              (List.findIdx (fun v => decide (v = x)) as) as ++
              List.drop (List.findIdx (fun v => decide (v = x)) as) as := by
            rw [List.take_append_drop]
            exact hmem
          simp only [List.mem_append] at hmem' ⊢
          rcases hmem' with htake | hdrop
          · exact Or.inl (Or.inr htake)
          · exact Or.inl (Or.inl hdrop)
        · simp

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
  · unfold rotateTour
    rw [ite_eq_right h]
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
    have hfind := List.findIdx_getElem
      (p := (fun v => decide (v = x))) (xs := l) (w := hlt)
    have hval := of_decide_eq_true hfind
    have hdrop : (l.drop (l.findIdx (fun v => decide (v = x)))).head? =
        some x := by
      rw [List.head?_drop]
      exact List.getElem?_eq_some_iff.mpr ⟨hlt, hval⟩
    cases l with
    | nil => simp at hx
    | cons hd tl =>
      have hhead_some : (hd :: tl).head? = some hd := rfl
      have hlast_some : (hd :: tl).getLast? = some hd := by
        rw [← hclosed]
        exact hhead_some
      have hAhead : ((hd :: tl).take
          ((hd :: tl).findIdx (fun v => decide (v = x)))).head?
          = (hd :: tl).head? := by
        rw [List.head?_take]
        rw [ite_eq_right (Nat.ne_of_gt hpos)]
      have hBlast : ((hd :: tl).drop
          ((hd :: tl).findIdx (fun v => decide (v = x)))).getLast?
          = (hd :: tl).getLast? := by
        rw [List.getLast?_drop]
        rw [ite_eq_right (Nat.not_le_of_gt hlt)]
      rw [hhead_some] at hAhead
      rw [hlast_some] at hBlast
      have hAB : (hd :: tl).take
          ((hd :: tl).findIdx (fun v => decide (v = x))) ++
          (hd :: tl).drop
          ((hd :: tl).findIdx (fun v => decide (v = x)))
          = hd :: tl :=
        List.take_append_drop _ _
      have hTake_eq : (hd :: tl).take
          ((hd :: tl).findIdx (fun v => decide (v = x)))
          = hd :: ((hd :: tl).take
          ((hd :: tl).findIdx (fun v => decide (v = x)))).tail :=
        List.eq_cons_of_mem_head? (by simp [hAhead])
      obtain ⟨p, hp⟩ : ∃ p, ((hd :: tl).take
          ((hd :: tl).findIdx (fun v => decide (v = x)))).getLast?
          = some p := by
        cases hc : ((hd :: tl).take
            ((hd :: tl).findIdx (fun v => decide (v = x)))).getLast?
          with
        | none =>
          have hnil : (hd :: tl).take
              ((hd :: tl).findIdx (fun v => decide (v = x))) = [] := by
            rw [List.getLast?_eq_none_iff] at hc
            exact hc
          rw [hnil] at hAhead
          simp at hAhead
        | some v => exact ⟨v, rfl⟩
      have hcp_l : (hd :: tl).consecutivePairs
          = ((hd :: tl).take
            ((hd :: tl).findIdx (fun v => decide (v = x)))).consecutivePairs
            ++ [(p, x)] ++ ((hd :: tl).drop
            ((hd :: tl).findIdx (fun v => decide (v = x)))).consecutivePairs := by
        have htmp := happ hp hdrop
        rw [hAB] at htmp
        exact htmp
      set T := (hd :: tl).take
        ((hd :: tl).findIdx (fun v => decide (v = x))) with hTdef
      set D := (hd :: tl).drop
        ((hd :: tl).findIdx (fun v => decide (v = x))) with hDdef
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

/-- Consecutive pairs of a tour are its arc sequence. -/
theorem consecutivePairs_tour (t : Tree V) : (Tree.tour t).consecutivePairs = Tree.arcTour t :=
  (Tree.arcTour_eq_zip t).symm

/-- Link two tours by rerooting each at its attach vertex, then splicing. -/
def ettLink [DecidableEq V] (tour₁ : List V) (x : V) (tour₂ : List V) (y : V) :
    List V :=
  Tree.spliceLink (rotateTour tour₁ x) (rotateTour tour₂ y) x

/-- The linked tour has the summed length plus one. -/
theorem ettLink_length [DecidableEq V] {tour₁ tour₂ : List V} {x y : V}
    (hx : x ∈ tour₁) (hy : y ∈ tour₂) :
    (ettLink tour₁ x tour₂ y).length = tour₁.length + tour₂.length + 1 := by
  unfold ettLink Tree.spliceLink
  simp only [List.length_append, List.length_cons, List.length_nil,
    rotateTour_length hx, rotateTour_length hy]

/-- The linked tour starts at the first attach vertex. -/
theorem ettLink_head [DecidableEq V] {tour₁ tour₂ : List V} {x y : V}
    (hx : x ∈ tour₁) :
    (ettLink tour₁ x tour₂ y).head? = some x := by
  unfold ettLink Tree.spliceLink
  simp [List.head?_append, rotateTour_head hx]

end EulerTourTree

end Cslib.Algorithms.Lean
