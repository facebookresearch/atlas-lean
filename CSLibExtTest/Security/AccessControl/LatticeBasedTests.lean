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

-- In the two-point lattice, low is below high. These truth tables give the expected
-- eligibility and access outcomes independently of the policy's implementation.
example (clear s : Bool) :
    SatisfiesLatticeAccessControl (fun _ : Unit => s) (fun _ : Unit => false)
      (fun _ : Unit => clear) (fun _ _ => !s || clear) (fun _ _ => False) (fun _ _ => False) false := by
  rw [satisfiesLatticeAccessControl_iff]
  cases clear <;> cases s <;> decide

-- A low clearance cannot make a high subject eligible; a high clearance cannot make a
-- low subject ineligible by the clearance rule alone.
example :
    ¬ SatisfiesLatticeAccessControl (fun _ : Unit => true) (fun _ : Unit => false)
      (fun _ : Unit => false) (fun _ _ => True) (fun _ _ => False) (fun _ _ => False) false := by
  rw [satisfiesLatticeAccessControl_iff]
  decide

example :
    ¬ SatisfiesLatticeAccessControl (fun _ : Unit => false) (fun _ : Unit => true)
      (fun _ : Unit => true) (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) false := by
  rw [satisfiesLatticeAccessControl_iff]
  decide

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
      (fun _ : Unit => false) (fun _ _ => True) (fun _ _ => False) (fun _ _ => False) true := by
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

end Cslib.Security.AccessControl.Tests
