/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.CompactBackwardOrbit

open Function

variable {X : Type*}

private def collapse (a : X) : X → X := fun _ ↦ a

private theorem iterateCollapse_self (a : X) (n : ℕ) : (collapse a)^[n] a = a := by
  cases n with
  | zero => rfl
  | succ n => rw [iterate_succ_apply']; rfl

-- The ambient Hausdorff space may be noncompact and the fibers may be infinite.
example [TopologicalSpace X] [T2Space X] (a b : X) :
    ∃ h : ℕ → X, h 0 = a ∧ (∀ n, h n ∈ ({a, b} : Set X)) ∧
      ∀ n, collapse a (h (n + 1)) = h n := by
  let K : Set X := {a, b}
  have ha : a ∈ K := Set.mem_insert _ _
  have compact : IsCompact K := isCompact_singleton.insert a
  have maps : Set.MapsTo (collapse a) K K := fun _ _ ↦ ha
  apply (exists_backwardOrbit_mem_iff (collapse a) continuous_const K compact maps a).mpr
  exact Set.mem_iInter.mpr (fun n ↦ ⟨a, ha, iterateCollapse_self a n⟩)

-- No compatible backward history exists from a point never in the one-step image.
example (a b : X) (distinct : a ≠ b) :
    ¬ ∃ h : ℕ → X, h 0 = b ∧ ∀ n, collapse a (h (n + 1)) = h n := by
  rintro ⟨h, start, step⟩
  exact distinct ((step 0).trans start)
