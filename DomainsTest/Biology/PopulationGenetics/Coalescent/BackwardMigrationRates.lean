/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.BackwardMigrationRates
import Mathlib.Tactic.NormNum

/-! # Checks of the backward migration rates -/

public section

open MeasureTheory Set
open Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards (Channel eventRate)

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.BackwardMigrationRates

open WantedExt.Biology.BackwardMigrationRatesWanted

/-- A daughter population holding a quarter of the receiving size gets a quarter of the flow. -/
example : daughterFlow 2 3 1 4 = 3 / 2 := by norm_num [daughterFlow]

/-- Constant inputs give a constant backward rate. -/
example : linearMigrationRate 1 0 2 0 4 0 7 = 1 / 2 := by norm_num [linearMigrationRate]

/-- One population of constant size one, with no migration. -/
private noncomputable def oneDeme :=
  backwardMigrationRates Unit (fun _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => one_pos)
    (fun _ _ _ _ => le_rfl) (fun _ => measurable_const) (fun _ _ => measurable_const)
    (fun l e _ _ _ _ => by
      rcases e with i | ⟨⟨i, j⟩, hij⟩
      · exact continuous_const.integrableOn_Icc
      · exact absurd (Subsingleton.elim i j) hij)

/-- The clock laws of the one-population model are probability measures. -/
example (l : Unit → ℕ) : IsProbabilityMeasure (oneDeme.1 l 0) :=
  (oneDeme.2.1 l 0 le_rfl).1

end DomainsTest.Biology.PopulationGenetics.Coalescent.BackwardMigrationRates
