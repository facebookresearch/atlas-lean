/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.BellLaPadula
import Mathlib.Data.Set.Insert

/-! # Regressions for the Bell–LaPadula basic security theorem -/

set_option autoImplicit false

namespace Cslib.Security.AccessControl.BellLaPadula.Tests

private abbrev Snapshot := State Unit Bool Bool Nat

private def observing : Set Bool := {true}
private def altering : Set Bool := {false}
private def highRead : Unit × Bool × Bool := ((), true, true)
private def lowWrite : Unit × Bool × Bool := ((), false, false)

private def readOnly : Snapshot where
  accesses := {highRead}
  matrix _ _ := Set.univ
  clearance _ := 1
  currentLevel _ := 0
  classification high := if high then 1 else 0

private def initial : Snapshot := { readOnly with accesses := ∅ }

private theorem initialSecure : Secure observing altering ∅ initial :=
  secure_iff.mpr fun x hx => (Set.notMem_empty x hx).elim

-- A high observation is allowed by high clearance, even with a low current level.
private theorem readOnlySecure : Secure observing altering ∅ readOnly := by
  apply secure_iff.mpr
  intro x hx
  have he : x = highRead := hx
  subst x
  refine accessOK_iff.mpr ⟨fun _ => le_rfl, Set.mem_univ _, fun _ => ⟨?_, ?_⟩⟩
  · intro _ p b hb hbw
    have h : ((), p, b) = highRead := hb
    have ht : b = true := congrArg (fun x => x.2.2) h
    have hf : b = false := hbw
    cases (ht.symm.trans hf)
  · intro h
    cases (show true = false from h)

-- Even trusted subjects cannot read an object above their clearance.
example : ¬ Secure observing altering Set.univ { readOnly with clearance := fun _ => 0 } := by
  intro h
  have hr := accessOK_iff.mp (secure_iff.mp h highRead rfl)
  exact (show ¬ (1 : Nat) ≤ 0 by decide) (hr.1 rfl)

private def badFlow : Snapshot := { readOnly with accesses := insert lowWrite readOnly.accesses }

-- Adding the low alteration invalidates both the retained observation and the new alteration.
example : ¬ AccessOK observing altering ∅ badFlow highRead := by
  intro h
  have hr := accessOK_iff.mp h
  have hle := (hr.2.2 (Set.notMem_empty ())).1 rfl false false (Set.mem_insert _ _) rfl
  exact (show ¬ (1 : Nat) ≤ 0 by decide) hle

example : ¬ AccessOK observing altering ∅ badFlow lowWrite := by
  intro h
  have hw := accessOK_iff.mp h
  have hle := (hw.2.2 (Set.notMem_empty ())).2 rfl true true (Set.mem_insert_of_mem _ rfl) rfl
  exact (show ¬ (1 : Nat) ≤ 0 by decide) hle

-- The same two accesses are permitted when the subject is trusted.
example : Secure observing altering Set.univ badFlow := by
  apply secure_iff.mpr
  rintro ⟨s, o, a⟩ _
  refine accessOK_iff.mpr ⟨fun _ => ?_, Set.mem_univ _, fun h => (h (Set.mem_univ _)).elim⟩
  cases o
  · exact (show (0 : Nat) ≤ 1 by decide)
  · exact le_rfl

-- Revoking permission invalidates a retained access even for a trusted subject.
private def revoked : Snapshot := { readOnly with matrix := fun _ _ => ∅ }

example : ¬ Secure observing altering Set.univ revoked := by
  intro h
  have hr := accessOK_iff.mp (secure_iff.mp h highRead rfl)
  exact Set.notMem_empty true hr.2.1

example : Secure observing altering Set.univ { revoked with accesses := ∅ } :=
  secure_iff.mpr fun x hx => (Set.notMem_empty x hx).elim

private def isolated : Snapshot := { initial with currentLevel := fun _ => 1 }

private def system : LTS Snapshot (Unit × Unit) where
  Tr s _ t := (s = initial ∧ t = readOnly) ∨ (s = isolated ∧ t = badFlow)

private theorem not_isolated {z : Snapshot} (h : z = initial ∨ z = readOnly) : z ≠ isolated := by
  intro he
  have hc := congrArg (fun t : Snapshot => t.currentLevel ()) he
  rcases h with rfl | rfl <;> cases hc

private theorem reached {z : Snapshot} (h : system.CanReach initial z) :
    z = initial ∨ z = readOnly := by
  obtain ⟨labels, htrace⟩ := h
  have hinv : system.TrInv (fun t => t = initial ∨ t = readOnly) := by
    intro s _ t htr hs
    rcases htr with ⟨_, ht⟩ | ⟨he, _⟩
    · exact Or.inr ht
    · exact (not_isolated hs he).elim
  exact LTS.mtrInv_of_trInv hinv initial labels z htrace (Or.inl rfl)

-- A transition in W can violate security without being an action from the initial state.
example : system.Tr isolated ((), ()) badFlow ∧ ¬ system.CanReach initial isolated :=
  ⟨Or.inr ⟨rfl, rfl⟩, fun h => not_isolated (reached h) rfl⟩

-- A client proves all reachable snapshots secure by checking only the reachable transition.
example : ∀ z, system.CanReach initial z → Secure observing altering ∅ z := by
  refine (basicSecurity observing altering ∅ system initial).2 ⟨initialSecure, ?_⟩
  intro s _ z hs htr
  rcases htr with ⟨_, rfl⟩ | ⟨he, _⟩
  · have hpost := secure_iff.mp readOnlySecure
    exact ⟨fun x hx => hpost x hx.1, fun x _ hbad hx => hbad (hpost x hx)⟩
  · exact (not_isolated (reached hs) he).elim

-- The rule-preservation corollary, with arbitrary state, attribute and action types.
example {S O A L R D : Type*} [PartialOrder L] (obs alt : Set A) (trusted : Set S)
    (W : LTS (State S O A L) (R × D)) (z₀ : State S O A L)
    (hrule : W.TrInv (Secure obs alt trusted)) (hinit : Secure obs alt trusted z₀) :
    ∀ z, W.CanReach z₀ z → Secure obs alt trusted z := by
  rintro z ⟨labels, htrace⟩
  exact LTS.mtrInv_of_trInv hrule z₀ labels z htrace hinit

end Cslib.Security.AccessControl.BellLaPadula.Tests
