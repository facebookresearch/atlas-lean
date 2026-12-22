/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra
import Mathlib.Tactic.NormNum

/-!
# Using the one-locus clock witnesses

An importing client can obtain distinct exponent vectors for the *same* initial family, model,
resident set and positive tolerances, and read off the invader and the two finite waiting times.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra

open BooleanCube (BoolCube)
open Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra

example {η cbar : ℝ} (hη : 0 < η) (hc : 0 < cbar) :
    let s : Finset (BoolCube 1) := {fun _ => false}
    let y : BoolCube 1 := fun _ => true
    let v := oneLocusMasses 1 0
    ∃ e₁ e₂ : BoolCube 1 → ℝ, e₁ ≠ e₂ ∧
      oneLocusModel.InitialCondition s v e₁ η cbar (oneLocusMasses 1) ∧
      oneLocusModel.InitialCondition s v e₂ η cbar (oneLocusMasses 1) ∧
      oneLocusModel.IsFirstInvader s v (initialExponent e₁) y (1 / 2) ∧
      oneLocusModel.IsFirstInvader s v (initialExponent e₂) y 1 := by
  obtain ⟨_, _, _, _, _, hw⟩ := oneLocus_clock_witnesses hη hc
  obtain ⟨hi₁, ht₁⟩ := hw (1 / 2) (Or.inl rfl)
  obtain ⟨hi₂, ht₂⟩ := hw 1 (Or.inr rfl)
  refine ⟨oneLocusMasses 0 (1 / 2), oneLocusMasses 0 1, ?_, hi₁, hi₂,
    (ht₁ _ _).2 ⟨rfl, rfl⟩, (ht₂ _ _).2 ⟨rfl, rfl⟩⟩
  intro h
  have he := congrFun h (fun _ => true)
  norm_num [oneLocusMasses] at he

end DomainsTest.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra
