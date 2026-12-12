/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.DLEFitchDistance

/-! # Reconciliation costs on small species and gene trees -/

open Phylogenetics.DLE

namespace DLEFitchDistanceTest

private def species : BinaryTree Unit := .node () (.node () .nil .nil) .nil

-- A, B and C have addresses 00, 01 and 1. The internal (A,C) fork maps to the root.
private def discordant : GeneTree :=
  .node (.leftAt [false, true]) (.node (.split false [false] []) (.leaf false) (.leaf false))
    (.leaf false)

private theorem fitsDiscordant : Fits species [] discordant :=
  .leftAt (.split false (.descend false .nil .leaf) .leaf)
    (.descend false .nil (.descend true .nil .leaf))

example : dlDistance species [] discordant = 4 := dlDistance_eq fitsDiscordant

private theorem noChanges : minimumFitchCost discordant = 0 :=
  Nat.eq_zero_of_le_zero (minimumFitchCost_le discordant (false, (false, (), ()), ()))

example : dleDistance species [] discordant = 4 := by
  rw [dleDistance_eq_dlDistance_add_minimumFitchCost fitsDiscordant,
    dlDistance_eq fitsDiscordant, noChanges]
  rfl

-- Two copies in the same species, in opposite compartments: one copy event suffices.
private def copies : GeneTree := .node (.leftAt []) (.leaf false) (.leaf true)

example : dleDistance .nil [] copies = 1 := by
  have hf : Fits .nil [] copies := .leftAt .leaf .leaf
  have h : minimumFitchCost copies = 0 :=
    Nat.eq_zero_of_le_zero (minimumFitchCost_le copies (true, (), ()))
  rw [dleDistance_eq_dlDistance_add_minimumFitchCost hf, dlDistance_eq hf, h]
  rfl

-- In sister species the same leaf observations require a cut and no duplication.
private def sisters : GeneTree := .node (.split false [] []) (.leaf false) (.leaf true)

example : dleDistance (.node () .nil .nil) [] sisters = 1 := by
  have hf : Fits (.node () .nil .nil) [] sisters := .split false .leaf .leaf
  obtain ⟨⟨b, u, v⟩, h⟩ : minimumFitchCost sisters ∈ Set.range (fitchCost sisters) :=
    Nat.sInf_mem ⟨_, (true, (), ()), rfl⟩
  rw [dleDistance_eq_dlDistance_add_minimumFitchCost hf, dlDistance_eq hf, ← h]
  cases b <;> rfl

-- When both daughters differ from a duplication's assigned genome, only one change is free.
example : fitchCost (.node (.rightAt []) (.leaf true) (.leaf true)) (false, (), ()) = 1 := rfl

end DLEFitchDistanceTest
