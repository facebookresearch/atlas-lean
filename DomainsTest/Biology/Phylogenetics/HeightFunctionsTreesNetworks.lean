/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HeightFunctionsTreesNetworks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Small examples for pair heights and triplets -/

open Domains.Biology.Phylogenetics.TripNet

-- Definition 2 has no diagonal: a one-taxon set admits exactly one height function.
example (h g : HeightFunction (Fin 1)) : h = g := by
  funext p
  have hle := Finset.card_le_one_of_subsingleton p.1
  have heq := p.2
  omega

-- The four-leaf tree (((a,b),c),d) displays ab|c and ac|d. In the order
-- ab, ac, ad, bc, bd, cd, its pair heights are (1,2,3,2,3,3). The precedence
-- constraints instead admit (1,2,3,3,3,3), with strictly larger objective.
private def feasibleFour (h : Fin 6 → ℕ) : Prop :=
  (∀ i, 1 ≤ h i ∧ h i ≤ 3) ∧ h 0 < h 1 ∧ h 0 < h 3 ∧ h 1 < h 2 ∧ h 1 < h 5

private def treeValues (i : Fin 6) : ℕ := if i = 0 then 1 else if i = 1 ∨ i = 3 then 2 else 3
private def optimalValues (i : Fin 6) : ℕ := if i = 0 then 1 else if i = 1 then 2 else 3

example : feasibleFour treeValues ∧ feasibleFour optimalValues ∧
    (∑ i, treeValues i) < ∑ i, optimalValues i := by
  unfold feasibleFour
  decide
