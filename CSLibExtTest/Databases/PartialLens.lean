/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Databases.PartialLens

namespace Bidirectional.PartialLensTest

open Bidirectional.PartialLens

-- A view paired with untouched state: all three ordinary lens laws hold.
private def firstLens : PartialLens (Bool × Nat) Bool :=
  ofTotal Prod.fst (fun v s ↦ (v, s.2))

example : firstLens.VeryWellBehavedOn Set.univ Set.univ := by
  apply (ofTotal_veryWellBehavedOn_iff _ _).mpr
  exact ⟨(ofTotal_wellBehavedOn_iff _ _).mpr ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩

-- Resetting the hidden state preserves PutGet but violates GetPut.
example : ¬ (ofTotal Prod.fst (fun v (_ : Bool × Nat) ↦ (v, 0))).WellBehavedOn
    Set.univ Set.univ := by
  intro h
  have bad := ((ofTotal_wellBehavedOn_iff _ _).mp h).1 (true, 1)
  have : (0 : Nat) = 1 := congrArg Prod.snd bad
  contradiction

-- Changing a view increments a counter. Successive changes have observable history,
-- so the first two laws hold but PutPut fails.
private def setVersion (v : Bool) (s : Bool × Nat) : Bool × Nat :=
  (v, if v = s.1 then s.2 else s.2 + 1)

example : (ofTotal Prod.fst setVersion).WellBehavedOn Set.univ Set.univ := by
  apply (ofTotal_wellBehavedOn_iff _ _).mpr
  exact ⟨fun s ↦ by simp [setVersion], fun _ _ ↦ rfl⟩

example : ¬ (ofTotal Prod.fst setVersion).VeryWellBehavedOn Set.univ Set.univ := by
  intro h
  have bad := ((ofTotal_veryWellBehavedOn_iff _ _).mp h).2 true false (false, 0)
  have : (2 : Nat) = 0 := congrArg Prod.snd bad
  contradiction

-- This partial lens accepts only writes of the current value. In particular a direct rewrite
-- can succeed while a sequence through an unavailable intermediate value is undefined.
private def unchangedOnly : PartialLens Bool Bool where
  get s := Part.some s
  put v s := if v = s then Part.some s else Part.none

private theorem none_le {T : Type*} (p : Part T) : Part.none ≤ p :=
  fun x hx ↦ (Part.notMem_none x hx).elim

example : unchangedOnly.VeryWellBehavedOn Set.univ Set.univ := by
  constructor
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro s _
      simp [unchangedOnly, Part.bind_some]
    · intro v _ s _
      by_cases h : v = s
      · subst v; simp [unchangedOnly]
      · simpa [unchangedOnly, h] using none_le (Part.some v)
  · intro v _ v' _ s _
    by_cases h : v = s
    · subst v; simp [unchangedOnly, Part.bind_some]
    · simpa [unchangedOnly, h] using none_le (unchangedOnly.put v' s)

example : ¬ unchangedOnly.TotalOn Set.univ Set.univ := by
  intro h
  exact h.2.2 true (Set.mem_univ _) false (Set.mem_univ _)

-- Total operations need not be well behaved: a constant view cannot store a requested true.
private def constOps := ofTotal (fun _ : Bool ↦ false) (fun _ s ↦ s)

example : constOps.DefinedOn Set.univ Set.univ :=
  ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

example : ¬ constOps.TotalOn Set.univ Set.univ := by
  intro h
  have bad := ((ofTotal_wellBehavedOn_iff _ _).mp h.1).2 true false
  contradiction

-- PutPut is one-way for partial operations: the direct write can exist when the first edit
-- in the two-step route does not. Requiring the opposite inequality would rule out this lens.
example : ¬ (unchangedOnly.put false false ≤
    (unchangedOnly.put true false).bind (unchangedOnly.put false)) := by
  intro h
  have mem := h false (Part.mem_some false)
  simp [unchangedOnly] at mem

-- Dropping part of the requested view is different from resetting hidden source data:
-- here GetPut holds but PutGet fails.
private def forgetTag := ofTotal (fun b : Bool ↦ (b, false)) (fun v _ ↦ v.1)

example : ¬ forgetTag.WellBehavedOn Set.univ Set.univ := by
  intro h
  have bad := ((ofTotal_wellBehavedOn_iff _ _).mp h).2 (false, true) false
  have : false = true := congrArg Prod.snd bad
  contradiction

-- Domain closure is part of the laws. A total identity lens respects the round trips, but
-- does not map a source set containing true into a view set containing only false.
example : ¬ (ofTotal (id : Bool → Bool) (fun v _ ↦ v)).WellBehavedOn Set.univ {false} := by
  intro h
  have bad := h.get_mem true (Set.mem_univ _) true (Part.mem_some true)
  simp at bad

end Bidirectional.PartialLensTest
