/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Computability.Distributed.LinearizabilityLocality

/-!
# Tests for Herlihy-Wing locality (composition direction)

Behavior checks for `linearizable_of_forall_proj` and
`linearizable_iff_forall_proj` over small concrete histories with a
register-like sequential spec (`specReg`) and the trivial spec (`specAll`).
-/

open Cslib.Distributed.Linearizability

namespace CslibTest.LinearizabilityLocality

/-- Register spec: `[]` is always legal; object 0 allows a write of 1
(alone or followed by a read of 1); object 1 allows a write of 7
(alone or followed by a read of 7). Reads are `op = 0`, writes `op = 1`. -/
def specReg : SeqSpec := fun o s =>
  s = [] ∨
    (o = 0 ∧ (s = [(1, 1, 0)] ∨ s = [(1, 1, 0), (0, 0, 1)])) ∨
    (o = 1 ∧ (s = [(1, 7, 0)] ∨ s = [(1, 7, 0), (0, 0, 7)]))

/-- Trivial spec accepting every sequence on every object. -/
def specAll : SeqSpec := fun _ _ => True

theorem specReg_nil : ∀ o, specReg o [] := fun _ => Or.inl rfl

theorem rt_nil : RespectsRT [] := by
  rw [RespectsRT]
  exact List.Pairwise.nil

theorem rt_single {a : OpRec} : RespectsRT [a] := by
  rw [RespectsRT, List.pairwise_cons]
  refine ⟨?_, List.Pairwise.nil⟩
  intro x hx
  simp at hx

theorem rt_pair {a b : OpRec} (h : ¬ b.hi < a.lo) : RespectsRT [a, b] := by
  rw [RespectsRT, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, List.Pairwise.nil⟩
  · intro x hx
    simp at hx
    subst hx
    exact h
  · intro x hx
    simp at hx

/-- Object 0: write 1 over `[0, 5]`; read 1 over `[6, 7]`. -/
def w0 : OpRec := ⟨0, 1, 1, 0, 0, 5, by decide⟩
def r0 : OpRec := ⟨0, 0, 0, 1, 6, 7, by decide⟩
/-- Object 1: write 7 over `[1, 2]`; read 7 over `[3, 4]`. -/
def w1 : OpRec := ⟨1, 1, 7, 0, 1, 2, by decide⟩
def r1 : OpRec := ⟨1, 0, 0, 7, 3, 4, by decide⟩
/-- Two-object history; object 1 is listed in non-real-time order. -/
def H : List OpRec := [w0, r1, w1, r0]

theorem w0_obj : w0.obj = 0 := rfl
theorem r0_obj : r0.obj = 0 := rfl
theorem w1_obj : w1.obj = 1 := rfl
theorem r1_obj : r1.obj = 1 := rfl

theorem lin0_ok : Linearizable specReg [w0, r0] := by
  refine ⟨?_, [w0, r0], List.Perm.rfl, ?_, ?_⟩
  · exact (by decide : WellFormed [w0, r0])
  · exact rt_pair (by decide : ¬ r0.hi < w0.lo)
  · intro o
    by_cases h : o = 0
    · subst h
      unfold specReg
      decide
    · have dw0 : decide (w0.obj = o) = false :=
        decide_eq_false (by rw [w0_obj]; omega)
      have dr0 : decide (r0.obj = o) = false :=
        decide_eq_false (by rw [r0_obj]; omega)
      have hf : [w0, r0].filter (fun r => r.obj = o) = [] := by
        simp [List.filter_nil, dw0, dr0]
      rw [hf]
      exact Or.inl rfl

theorem lin1_ok : Linearizable specReg [r1, w1] := by
  refine ⟨?_, [w1, r1], List.Perm.swap r1 w1 [], ?_, ?_⟩
  · exact (by decide : WellFormed [r1, w1])
  · exact rt_pair (by decide : ¬ r1.hi < w1.lo)
  · intro o
    by_cases h : o = 1
    · subst h
      unfold specReg
      decide
    · have dw1 : decide (w1.obj = o) = false :=
        decide_eq_false (by rw [w1_obj]; omega)
      have dr1 : decide (r1.obj = o) = false :=
        decide_eq_false (by rw [r1_obj]; omega)
      have hf : [w1, r1].filter (fun r => r.obj = o) = [] := by
        simp [List.filter_nil, dw1, dr1]
      rw [hf]
      exact Or.inl rfl

theorem lin_empty : Linearizable specReg [] :=
  ⟨by decide, [], List.Perm.rfl, rt_nil, fun o => Or.inl rfl⟩

/-- Positive merge: every projection is linearizable, so `H` is. -/
theorem pos_merge : Linearizable specReg H := by
  have hwf : WellFormed H := by decide
  have hall : ∀ o, Linearizable specReg (proj H o) := by
    intro o
    by_cases h0 : o = 0
    · subst h0
      rw [show proj H 0 = [w0, r0] from by decide]
      exact lin0_ok
    · by_cases h1 : o = 1
      · subst h1
        rw [show proj H 1 = [r1, w1] from by decide]
        exact lin1_ok
      · have dw0 : decide (w0.obj = o) = false :=
          decide_eq_false (by rw [w0_obj]; omega)
        have dr0 : decide (r0.obj = o) = false :=
          decide_eq_false (by rw [r0_obj]; omega)
        have dw1 : decide (w1.obj = o) = false :=
          decide_eq_false (by rw [w1_obj]; omega)
        have dr1 : decide (r1.obj = o) = false :=
          decide_eq_false (by rw [r1_obj]; omega)
        have hpo : proj H o = [] := by
          simp [proj, H, List.filter_nil, dw0, dr0, dw1, dr1]
        rw [hpo]
        exact lin_empty
  exact linearizable_of_forall_proj specReg H hwf hall

/-- Ill-formed history: both ops span event positions 0 and 1. -/
def u0 : OpRec := ⟨0, 1, 5, 0, 0, 1, by decide⟩
def u1 : OpRec := ⟨1, 0, 0, 0, 0, 1, by decide⟩
def H2 : List OpRec := [u0, u1]

theorem neg_wf_proj0 : Linearizable specAll (proj H2 0) := by
  rw [show proj H2 0 = [u0] from by decide]
  refine ⟨?_, [u0], List.Perm.rfl, rt_single, ?_⟩
  · exact (by decide : WellFormed [u0])
  · exact fun _ => True.intro

theorem neg_wf_proj1 : Linearizable specAll (proj H2 1) := by
  rw [show proj H2 1 = [u1] from by decide]
  refine ⟨?_, [u1], List.Perm.rfl, rt_single, ?_⟩
  · exact (by decide : WellFormed [u1])
  · exact fun _ => True.intro

/-- Each projection is linearizable, but `H2` is not well formed. -/
theorem neg_wf_whole : ¬ Linearizable specAll H2 := by
  rintro ⟨hwf, -⟩
  exact absurd hwf (by decide : ¬ WellFormed H2)

/-- Object 0: write 1, then a read of 2 strictly afterwards. -/
def wA : OpRec := ⟨0, 1, 1, 0, 0, 1, by decide⟩
def rB : OpRec := ⟨0, 0, 0, 2, 2, 3, by decide⟩
def H3 : List OpRec := [wA, rB]

theorem neg_spec_proj0 : ¬ Linearizable specReg (proj H3 0) := by
  rw [show proj H3 0 = [wA, rB] from by decide]
  rintro ⟨_hwf, lin, hperm, hrt, hleg⟩
  have hlen : lin.length = 2 := by simp [hperm.length_eq]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hn : [wA, rB].Nodup := by decide
  have hxy : x ≠ y := by
    have hnd := hperm.nodup_iff.mpr hn
    simp [List.nodup_cons] at hnd
    exact hnd
  have hx : x = wA ∨ x = rB := by
    have hm := hperm.mem_iff.mp (by simp : x ∈ [x, y])
    simpa using hm
  have hy : y = wA ∨ y = rB := by
    have hm := hperm.mem_iff.mp (by simp : y ∈ [x, y])
    simpa using hm
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact absurd (hleg 0) (by unfold specReg; decide)
  · have hrt' : ¬ wA.hi < rB.lo := by
      rw [RespectsRT, List.pairwise_cons] at hrt
      exact hrt.1 wA (by simp)
    exact absurd (by decide : wA.hi < rB.lo) hrt'
  · exact absurd rfl hxy

/-- Via the iff, forward direction: a bad projection kills the whole. -/
theorem neg_spec_whole : ¬ Linearizable specReg H3 := by
  intro h
  have hwf : WellFormed H3 := by decide
  have h0 := (linearizable_iff_forall_proj specReg specReg_nil H3 hwf).mp h 0
  exact neg_spec_proj0 h0

/-- Empty history through the iff (needs `specReg_nil`). -/
theorem empty_via_iff : Linearizable specReg [] := by
  have hnil : ∀ o, Linearizable specReg (proj [] o) := by
    intro o
    simpa [proj, List.filter_nil] using lin_empty
  have hwf : WellFormed ([] : List OpRec) := by decide
  exact (linearizable_iff_forall_proj specReg specReg_nil [] hwf).mpr hnil

def H1 : List OpRec := [w0]

theorem single_op : Linearizable specReg H1 := by
  show Linearizable specReg [w0]
  refine ⟨?_, [w0], List.Perm.rfl, rt_single, ?_⟩
  · exact (by decide : WellFormed [w0])
  · intro o
    by_cases h : o = 0
    · subst h
      unfold specReg
      decide
    · have dw0 : decide (w0.obj = o) = false :=
        decide_eq_false (by rw [w0_obj]; omega)
      have hf : [w0].filter (fun r => r.obj = o) = [] := by
        simp [List.filter_nil, dw0]
      rw [hf]
      exact Or.inl rfl

end CslibTest.LinearizabilityLocality
