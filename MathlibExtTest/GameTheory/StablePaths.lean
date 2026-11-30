/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StablePaths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MathlibExtTest.GameTheory.StablePaths

open SimpleGraph MathlibExt.GameTheory.StablePaths

-- The DISAGREE triangle (§III, Figure 3), with one extra isolated vertex.
private def triangle : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u ≠ 3 ∧ v ≠ 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem e10 : triangle.Adj 1 0 := by
  change (1 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ 3 ∧ (0 : Fin 4) ≠ 3
  decide

private theorem e20 : triangle.Adj 2 0 := by
  change (2 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 3 ∧ (0 : Fin 4) ≠ 3
  decide

private theorem e12 : triangle.Adj 1 2 := by
  change (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3
  decide

private theorem e21 : triangle.Adj 2 1 := e12.symm

private def direct1 : triangle.Walk 1 0 := e10.toWalk
private def direct2 : triangle.Walk 2 0 := e20.toWalk
private def via2 : triangle.Walk 1 0 := .cons e12 direct2
private def via1 : triangle.Walk 2 0 := .cons e21 direct1

private def allowed (u : Fin 4) : Set (triangle.Walk u 0) :=
  Fin.cases {Walk.nil} (Fin.cases {direct1, via2} (Fin.cases {direct2, via1} (fun _ ↦ ∅))) u

private theorem simple_allowed {u : Fin 4} {p : triangle.Walk u 0} (hp : p ∈ allowed u) :
    p.IsPath := by
  fin_cases u
  · have h : p = Walk.nil := hp
    exact h ▸ Walk.IsPath.nil
  · obtain rfl | rfl : p = direct1 ∨ p = via2 := hp
    · exact e10.isPath_toWalk
    · exact Walk.IsPath.mk' (by decide)
  · obtain rfl | rfl : p = direct2 ∨ p = via1 := hp
    · exact e20.isPath_toWalk
    · exact Walk.IsPath.mk' (by decide)
  · exact False.elim hp

private def problem : Instance triangle 0 where
  permitted := allowed
  isPath_of_mem := simple_allowed
  nil_mem := rfl
  rank p := p.val.length
  rank_pos p hu := Nat.pos_of_ne_zero fun h ↦ hu (Walk.eq_of_length_eq_zero h)
  rank_nil := rfl
  rank_ne_of_snd_ne := by
    intro u p q hu h
    fin_cases u
    · exact (hu rfl).elim
    · obtain hp | hp : p.val = direct1 ∨ p.val = via2 := p.property <;>
      obtain hq | hq : q.val = direct1 ∨ q.val = via2 := q.property <;>
      first | exact (h (congrArg Walk.snd (hp.trans hq.symm))).elim | rw [hp, hq]; decide
    · obtain hp | hp : p.val = direct2 ∨ p.val = via1 := p.property <;>
      obtain hq | hq : q.val = direct2 ∨ q.val = via1 := q.property <;>
      first | exact (h (congrArg Walk.snd (hp.trans hq.symm))).elim | rw [hp, hq]; decide
    · exact False.elim p.property

local notation "Route(" u ")" => {p // p ∈ problem.permitted u}
private abbrev Assignment := (u : Fin 4) → Option Route(u)

private def root : Route(0) := ⟨.nil, problem.nil_mem⟩
private def d1 : Route(1) := ⟨direct1, Or.inl rfl⟩
private def d2 : Route(2) := ⟨direct2, Or.inl rfl⟩
private def v2 : Route(1) := ⟨via2, Or.inr rfl⟩
private def v1 : Route(2) := ⟨via1, Or.inr rfl⟩

private theorem routes1 (p : Route(1)) : p = d1 ∨ p = v2 :=
  (show p.val = direct1 ∨ p.val = via2 from p.property).imp Subtype.ext Subtype.ext

private theorem routes2 (p : Route(2)) : p = d2 ∨ p = v1 :=
  (show p.val = direct2 ∨ p.val = via1 from p.property).imp Subtype.ext Subtype.ext

private def assignment (a : Option Route(1)) (b : Option Route(2)) : Assignment :=
  Fin.cases (some root) (Fin.cases a (Fin.cases b (fun _ ↦ none)))

-- The destination has its length-zero route, whereas the isolated vertex permits no route.
example : Walk.nil ∈ problem.permitted 0 := problem.nil_mem
example (p : Route(3)) : False := p.property
example : (Walk.cons (e10.symm) direct1) ∉ problem.permitted 0 := by
  rw [problem.mem_permitted_destination_iff]
  intro h
  have := congrArg Walk.length h
  contradiction

-- Independent enumeration: both direct routes have rank 1; both indirect routes have rank 2.
example : problem.rank d1 = 1 ∧ problem.rank d2 = 1 ∧
    problem.rank v2 = 2 ∧ problem.rank v1 = 2 := ⟨rfl, rfl, rfl, rfl⟩

-- With both direct routes, vertex 1 can improve by prepending 1 to vertex 2's route.
example : ¬ problem.IsStable (assignment (some d1) (some d2)) := by
  intro h
  have hle := ((isStable_iff _ _).mp h).2 1 (by decide) |>.2 v2 2 e12 d2 rfl rfl
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hle

-- Choosing no route is not stable if the direct extension of the destination's route exists.
example : ¬ problem.IsStable (assignment none (some d2)) := by
  intro h
  have hle := ((isStable_iff _ _).mp h).2 1 (by decide) |>.2 d1 0 e10 root rfl rfl
  exact (by decide : ¬ (1 : ℕ) ≤ 0) hle

-- With both indirect routes, the next hop of vertex 1 does not choose its suffix.
example : ¬ problem.IsStable (assignment (some v2) (some v1)) := by
  intro h
  obtain ⟨v, e, q, hq, heq⟩ := ((isStable_iff _ _).mp h).2 1 (by decide) |>.1 v2 rfl
  have hv : (2 : Fin 4) = v := by
    simpa only [v2, via2, Walk.snd_cons] using congrArg Walk.snd heq
  subst v
  have h' : v1 = q := Option.some.inj hq
  subst q
  exact (by decide : ¬ (2 : ℕ) = 3) (congrArg Walk.length heq)

-- If vertex 1 routes directly and vertex 2 routes through 1, only vertex 2 can
-- choose its indirect route: prepending 1 to 2's current route would repeat 1.
private theorem direct1_indirect2_stable : problem.IsStable (assignment (some d1) (some v1)) := by
  apply (isStable_iff _ _).mpr
  refine ⟨rfl, fun u hu ↦ ?_⟩
  fin_cases u
  · exact (hu rfl).elim
  · constructor
    · intro p hp
      have heq : d1 = p := Option.some.inj hp
      subst p
      exact ⟨0, e10, root, rfl, rfl⟩
    · intro p v e q hq heq
      obtain rfl | rfl := routes1 p
      · exact Nat.le_refl 1
      · have hv : (2 : Fin 4) = v := by
          simpa only [v2, via2, Walk.snd_cons] using congrArg Walk.snd heq
        subst v
        have h' : v1 = q := Option.some.inj hq
        subst q
        exact ((by decide : ¬ (2 : ℕ) = 3) (congrArg Walk.length heq)).elim
  · constructor
    · intro p hp
      have heq : v1 = p := Option.some.inj hp
      subst p
      exact ⟨1, e21, d1, rfl, rfl⟩
    · intro p _ _ _ _ _
      obtain rfl | rfl := routes2 p <;> decide
  · exact ⟨fun p _ ↦ p.property.elim, fun p _ _ _ _ _ ↦ p.property.elim⟩

-- The opposite assignment is stable by the same independent enumeration, now at vertex 2.
example : problem.IsStable (assignment (some v2) (some d2)) := by
  apply (isStable_iff _ _).mpr
  refine ⟨rfl, fun u hu ↦ ?_⟩
  fin_cases u
  · exact (hu rfl).elim
  · constructor
    · intro p hp
      have heq : v2 = p := Option.some.inj hp
      subst p
      exact ⟨2, e12, d2, rfl, rfl⟩
    · intro p _ _ _ _ _
      obtain rfl | rfl := routes1 p <;> decide
  · constructor
    · intro p hp
      have heq : d2 = p := Option.some.inj hp
      subst p
      exact ⟨0, e20, root, rfl, rfl⟩
    · intro p v e q hq heq
      obtain rfl | rfl := routes2 p
      · exact Nat.le_refl 1
      · have hv : (1 : Fin 4) = v := by
          simpa only [v1, via1, Walk.snd_cons] using congrArg Walk.snd heq
        subst v
        have h' : v2 = q := Option.some.inj hq
        subst q
        exact ((by decide : ¬ (2 : ℕ) = 3) (congrArg Walk.length heq)).elim
  · exact ⟨fun p _ ↦ p.property.elim, fun p _ _ _ _ _ ↦ p.property.elim⟩

-- Concrete data: the two rim edges close the cycle, and each splice uses the
-- other's direct route, giving rank 2 compared with the current spoke's rank 1.
private def pivot (i : Fin 2) : Fin 4 := Fin.cases 1 (fun _ ↦ 2) i

private def triangleWheel : DisputeWheel problem 2 where
  pivot := pivot
  spoke i := Fin.cases d1 (fun _ ↦ d2) i
  rim i := SimpleGraph.Adj.toWalk (by
    fin_cases i
    · exact e12
    · exact e21)
  rim_pos i := by fin_cases i <;> decide
  splice_mem i := by fin_cases i <;> exact Or.inr rfl
  rank_le i := by fin_cases i <;> decide

example : Nonempty (DisputeWheel problem 2) := ⟨triangleWheel⟩
example : ¬ Nonempty (DisputeWheel problem 1) := fun ⟨W⟩ ↦ (by decide : ¬ 2 ≤ 1) W.two_le

-- A second instance permits every simple path. Score by length first, then by
-- next hop: this distinguishes different next hops even at the same length.
private abbrev complete : SimpleGraph (Fin 4) := ⊤

private theorem edge {u v : Fin 4} (h : u ≠ v) : complete.Adj u v := h

private def allSimple : Instance complete 0 where
  permitted _ := {p | p.IsPath}
  isPath_of_mem h := h
  nil_mem := Walk.IsPath.nil
  rank p := 4 * p.val.length + p.val.snd.val
  rank_pos p hu := by
    have hn : p.val.length ≠ 0 := fun h ↦ hu (Walk.eq_of_length_eq_zero h)
    omega
  rank_nil := rfl
  rank_ne_of_snd_ne p q _ h heq := by
    apply h
    apply Fin.ext
    have hp := p.val.snd.isLt
    have hq := q.val.snd.isLt
    omega

-- The three-pivot wheel traverses 1, 2, 3 twice. At vertex 1 the spoke is
-- 1-2-0, exactly the rim-plus-next-spoke splice, so weak preference is essential.
private def repeatedPivot : Fin 6 → Fin 4 := ![1, 2, 3, 1, 2, 3]

private def repeatedRim (i : Fin 6) : complete.Walk (repeatedPivot i) (repeatedPivot (i + 1)) :=
  (edge (by fin_cases i <;> decide)).toWalk

private def repeatedSpoke (i : Fin 6) : complete.Walk (repeatedPivot i) 0 :=
  if h : repeatedPivot i = 1 then
    (Walk.cons (edge (by decide : (1 : Fin 4) ≠ 2))
      (edge (by decide : (2 : Fin 4) ≠ 0)).toWalk).copy h.symm rfl
  else (edge (by fin_cases i <;> decide)).toWalk

private def tiedWheel : DisputeWheel allSimple 6 where
  pivot := repeatedPivot
  rim := repeatedRim
  spoke i := ⟨repeatedSpoke i, Walk.IsPath.mk' (by fin_cases i <;> decide)⟩
  rim_pos i := by fin_cases i <;> decide
  splice_mem i := Walk.IsPath.mk' (by fin_cases i <;> decide)
  rank_le i := by fin_cases i <;> decide

example : tiedWheel.pivot 0 = tiedWheel.pivot 3 := rfl
example : allSimple.rank (tiedWheel.spoke 0) =
    allSimple.rank ⟨_, tiedWheel.splice_mem 0⟩ := rfl

end MathlibExtTest.GameTheory.StablePaths
