/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.LatticeBased
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice

/-! # Regressions for lattice-based access control -/

namespace Cslib.Security.AccessControl.Tests

-- Low clearance permits login at low only; high clearance permits both levels.
-- In either case the only existing subject has label high.
example (clear : Bool) :
    SatisfiesLatticeAccessControl (fun _ : Unit => true) (fun _ : Unit => false)
      (fun _ : Unit => clear) (fun _ ℓ => !ℓ || clear) (fun _ _ => False) (fun _ _ => False) false := by
  rw [satisfiesLatticeAccessControl_iff]
  cases clear <;> decide

-- A low clearance cannot make a high login eligible.
example :
    ¬ SatisfiesLatticeAccessControl (fun _ : Unit => true) (fun _ : Unit => false)
      (fun _ : Unit => false) (fun _ _ => True) (fun _ _ => False) (fun _ _ => False) false := by
  rw [satisfiesLatticeAccessControl_iff]
  decide

-- A high clearance must allow login at low even though the only subject has label high.
example :
    ¬ SatisfiesLatticeAccessControl (fun _ : Unit => true) (fun _ : Unit => false)
      (fun _ : Unit => true) (fun _ ℓ => ℓ = true) (fun _ _ => False) (fun _ _ => False) false := by
  rw [satisfiesLatticeAccessControl_iff]
  decide

-- Client: recover clearance eligibility for a particular subject from the label-based rule.
example {User Subject Object Level : Type*} [Lattice Level] [Finite Level]
    {subjectLabel : Subject → Level} {objectLabel : Object → Level} {clearance : User → Level}
    {mayLoginAt : User → Level → Prop} {canRead canWrite : Subject → Object → Prop} {strict : Bool}
    (h : SatisfiesLatticeAccessControl subjectLabel objectLabel clearance mayLoginAt
      canRead canWrite strict) (u : User) (s : Subject) :
    mayLoginAt u (subjectLabel s) ↔ subjectLabel s ≤ clearance u :=
  (satisfiesLatticeAccessControl_iff.mp h).1 u (subjectLabel s)

-- With just one possible access, a read is safe except from a high object to a low subject.
example (s o : Bool) :
    SatisfiesLatticeAccessControl (fun _ : Unit => s) (fun _ : Unit => o)
      (fun _ : Unit => true) (fun _ _ => True) (fun _ _ => True) (fun _ _ => False) false ↔
      (!o || s) = true := by
  rw [satisfiesLatticeAccessControl_iff]
  cases s <;> cases o <;> decide

-- Liberal writes forbid high-to-low; strict writes also forbid low-to-high.
example (s o : Bool) :
    SatisfiesLatticeAccessControl (fun _ : Unit => s) (fun _ : Unit => o)
      (fun _ : Unit => true) (fun _ _ => True) (fun _ _ => False) (fun _ _ => True) false ↔
      (!s || o) = true := by
  rw [satisfiesLatticeAccessControl_iff]
  cases s <;> cases o <;> decide

example (s o : Bool) :
    SatisfiesLatticeAccessControl (fun _ : Unit => s) (fun _ : Unit => o)
      (fun _ : Unit => true) (fun _ _ => True) (fun _ _ => False) (fun _ _ => True) true ↔
      (s == o) = true := by
  rw [satisfiesLatticeAccessControl_iff]
  cases s <;> cases o <;> decide

-- The two middle labels in the diamond are incomparable, so this liberal write is forbidden.
example :
    ¬ SatisfiesLatticeAccessControl
      (fun _ : Unit => (true, false)) (fun _ : Unit => (false, true))
      (fun _ : Unit => (true, true)) (fun _ _ => True) (fun _ _ => False) (fun _ _ => True) false := by
  rw [satisfiesLatticeAccessControl_iff]
  decide

-- Even at matching labels, the policy need not grant either permission.
example :
    SatisfiesLatticeAccessControl (fun _ : Unit => false) (fun _ : Unit => false)
      (fun _ : Unit => false) (fun _ ℓ => ℓ = false) (fun _ _ => False) (fun _ _ => False) true := by
  rw [satisfiesLatticeAccessControl_iff]
  decide

-- This permitted low-to-high copy preserves low equivalence for these concrete stores,
-- which initially agree only on the low object. Check the updates directly.
example :
    InformationFlow.LowEquiv (id : Bool → Bool) false (fun _ => false) id ∧
    InformationFlow.LowEquiv (id : Bool → Bool) false
      (Function.update (fun _ => false) true false) (Function.update id true false) := by
  simp only [InformationFlow.lowEquiv_iff]
  decide

-- Client: a low subject reads the low object and writes the high object. The low observation
-- is unchanged even though the two stores can disagree on the high object.
example (σ₁ σ₂ : Bool → Bool) (hσ : InformationFlow.LowEquiv id false σ₁ σ₂) :
    InformationFlow.LowEquiv id false
      (Function.update σ₁ true (σ₁ false)) (Function.update σ₂ true (σ₂ false)) := by
  have h : SatisfiesLatticeAccessControl (fun _ : Unit => false) (id : Bool → Bool)
      (fun _ : Unit => true) (fun _ _ => True) (fun _ o => o = false) (fun _ o => o = true) false := by
    rw [satisfiesLatticeAccessControl_iff]
    decide
  exact h.lowEquiv_update_of_read_write (s := ()) (src := false) (dst := true) rfl rfl hσ

private inductive CopyObject where
  | source | destination
  deriving DecidableEq

private def strictStore₁ : CopyObject → Bool
  | .source => true
  | .destination => false

private def strictStore₂ (o : CopyObject) : Bool := decide (o = .source)

private def copyToDestination (store : CopyObject → Bool) : CopyObject → Bool :=
  Function.update store .destination (store .source)

-- Both objects are visible in the strict-mode fixture. In both stores the destination
-- starts at false, then takes the common source value true. Compute both complete stores
-- independently of the copy-preservation theorem.
example :
    strictStore₁ .source = true ∧ strictStore₂ .source = true ∧
    strictStore₁ .destination = false ∧ strictStore₂ .destination = false ∧
    copyToDestination strictStore₁ = (fun _ => true) ∧
    copyToDestination strictStore₂ = (fun _ => true) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> funext o <;> cases o <;> decide

-- Strict-mode client: the two distinct objects and the subject have the same label as the
-- observer, so the copy must preserve agreement at the visible destination as well.
example :
    InformationFlow.LowEquiv (fun _ : CopyObject => false) false
      (copyToDestination strictStore₁) (copyToDestination strictStore₂) := by
  have h : SatisfiesLatticeAccessControl (fun _ : Unit => false) (fun _ : CopyObject => false)
      (fun _ : Unit => false) (fun _ ℓ => ℓ = false)
      (fun _ o => o = .source) (fun _ o => o = .destination) true := by
    refine satisfiesLatticeAccessControl_iff.mpr ⟨?_, ?_, ?_⟩
    · intro _ ℓ
      cases ℓ <;> decide
    · intro _ _ _
      exact le_rfl
    · intro _ _ _
      exact ⟨le_rfl, fun _ => le_rfl⟩
  have hσ : InformationFlow.LowEquiv (fun _ : CopyObject => false) false strictStore₁ strictStore₂ := by
    apply InformationFlow.lowEquiv_iff.mpr
    intro o _
    cases o <;> decide
  exact h.lowEquiv_update_of_read_write (s := ()) (src := .source) (dst := .destination) rfl rfl hσ

end Cslib.Security.AccessControl.Tests
