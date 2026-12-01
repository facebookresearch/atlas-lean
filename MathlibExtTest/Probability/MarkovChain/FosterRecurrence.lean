/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Probability.Kernel.Irreducible
import MathlibExt.Probability.MarkovChain.FosterRecurrence

/-! Concrete checks for positive-time return, irreducibility and transition averages. -/

open MeasureTheory ProbabilityTheory MarkovChainRecurrence
open scoped ENNReal NNReal

/-- A path that starts at `false` but is always `true` later does not return to `false`. -/
example : (fun n : ℕ => if n = 0 then false else true) ∉ returnPaths false := by
  rw [mem_returnPaths]
  rintro ⟨n, hn⟩
  simp at hn

/-- A path that is `true` at time one belongs to the positive-time return event for `true`. -/
example : (fun n : ℕ => if n = 0 then false else true) ∈ returnPaths true := by
  apply mem_returnPaths.mpr
  exact ⟨0, rfl⟩

/-- The two-state identity chain cannot travel between distinct states, even in several steps. -/
example : ¬ Kernel.IsIrreducible Measure.count (Kernel.id : Kernel Bool Bool) := by
  intro hirr
  have hcount : 0 < Measure.count ({true} : Set Bool) := by simp
  obtain ⟨n, hn⟩ := hirr.irreducible (measurableSet_singleton true) hcount false
  change 0 < ((1 : Kernel Bool Bool) ^ n) false {true} at hn
  rw [one_pow] at hn
  change 0 < Kernel.id false ({true} : Set Bool) at hn
  rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton true)] at hn
  simp at hn

/-- In the identity chain on one state, a return is certain under the point-mass path law. -/
example : IsRecurrent (Kernel.id : Kernel Unit Unit) := by
  rw [isRecurrent_iff]
  intro x
  have hreturn : returnPaths x = Set.univ :=
    Set.eq_univ_of_forall fun ω => mem_returnPaths.mpr ⟨0, Subsingleton.elim (ω 1) x⟩
  rw [hreturn]
  exact measure_univ

/-- The identity kernel's transition average selects the value at the current state. -/
example : stepMean (Kernel.id : Kernel Bool Bool) (fun b => if b then 3 else 1) true = 3 := by
  rw [stepMean_eq_tsum]
  have hpoint (b : Bool) : (Kernel.id : Kernel Bool Bool) true {b} = if b = true then 1 else 0 := by
    cases b <;> simp [Kernel.id_apply, Measure.dirac_apply']
  simp [hpoint]
