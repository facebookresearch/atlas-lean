/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NearCutCurrentAuditBudget
import Mathlib.Tactic

open InformationTheory

-- On five sites with jumps of size at most two, orienting just the adjacent internal
-- thresholds suffices. The pair (2,3) cannot be dropped even if all other pairs are tagged.
private abbrev determine (E : ℕ → ℕ → Prop) :=
  let C := fun (f : ℕ → ℕ → ℤ) k l => ∑ i∈Finset.range k,∑ j∈Finset.range l,f i j
  let good := fun (f : ℕ → ℕ → ℤ) => (∀ i < 5,∀ j < 5,0≤f i j ∧
    (i+2 < j ∨ j+2 < i → f i j=0)) ∧ ∀ i < 5,(∑ j∈Finset.range 5,f i j)=∑ j∈Finset.range 5,f j i
  ∀ f g,good f → good g → (∀ k≤5,C f k 5=C g k 5 ∧ C f 5 k=C g 5 k) →
    (∀ k≤5,∀ l≤5,C f k l+C f l k=C g k l+C g l k) →
    (∀ k≤5,∀ l≤5,E k l → C f k l=C g k l) → ∀ i < 5,∀ j < 5,f i j=g i j

example : determine (fun i j => j=i+1) ∧
    ¬determine (fun i j => (i,j)≠(2,3) ∧ (i,j)≠(3,2)) := by
  refine ⟨(near_cut_current_audit_budget 5 2 _).mpr (by intros; left; omega),?_⟩
  intro h; have e := (near_cut_current_audit_budget 5 2 _).mp h 2 3
    (by decide) (by decide) (by decide) (by decide)
  simp at e
