/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.RNALigandMacrorates
import Mathlib.Tactic.NormNum

/-! # A two-conformation landscape with exactly one ligand binding pocket -/

@[expose] public section

open FiniteKinetics RNALigand Function

private noncomputable def model : Landscape Bool where
  pocket x := x = true
  moves := ⊤
  energy _ := 0
  binding := ⟨-2, by norm_num⟩
  invTemp := ⟨1, by norm_num⟩
  folding := 7
  association := 4
  dissociation := 3

private def boundIndex : {x // model.pocket x} := ⟨true, rfl⟩

-- A free non-pocket conformation cannot bind, even though it neighbors the binding conformation.
example : model.microRate (.inl false) (.inr boundIndex) = 0 := by
  rw [model.association_microRate]
  simp [boundIndex]

-- Half of the free equilibrium mass has a pocket, while all the bound mass can dissociate.
example : coarseRate model.weight model.microRate
    (({false, true} : Finset Bool).map Embedding.inl) (({boundIndex} : Finset _).map Embedding.inr) = 2 := by
  rw [model.association_coarseRate]
  norm_num [Landscape.partition, Landscape.weight, Landscape.stateEnergy, model, boundIndex]

example : coarseRate model.weight model.microRate (({boundIndex} : Finset _).map Embedding.inr)
    (({false, true} : Finset Bool).map Embedding.inl) = 3 * Real.exp (-2) := by
  rw [model.dissociation_coarseRate]
  norm_num [Landscape.partition, Landscape.weight, Landscape.stateEnergy, model, boundIndex]
