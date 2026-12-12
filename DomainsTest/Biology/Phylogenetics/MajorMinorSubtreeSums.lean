/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MajorMinorSubtreeSums

/-! # Examples of the two subtree-size sums -/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

private def tip : PlaneTree Unit := .leaf ()
private def cherry := node tip tip
private def three := node cherry tip
private def four := node cherry cherry

example : tip.subtreeProfile = (1, 0, 0) := rfl
example : four.subtreeProfile = (4, 4, 4) := rfl
example : (node tip three).subtreeProfile = (4, 6, 3) := rfl

-- At five leaves both root splits maximize the minor sum, but only the 3:2 split minimizes
-- Colless. In particular one must not reverse the implication about Colless minimizers.
example : (node four tip).subtreeProfile = (5, 8, 5) ∧
    (node three cherry).subtreeProfile = (5, 7, 5) := by decide
example : (node four tip).collessIndex = 3 ∧ (node three cherry).collessIndex = 2 := by decide

-- The same traversal returns different profiles, but the same cost, for the two five-leaf splits.
example : tip.subtreeProfileWithVisits = ((1, 0, 0), 1) := rfl
example : (node four tip).subtreeProfileWithVisits = ((5, 8, 5), 9) ∧
    (node three cherry).subtreeProfileWithVisits = ((5, 7, 5), 9) := by decide
example : (node four tip).profileVisits = 9 := rfl
example : minCollessSubSackin 0 = 0 ∧ minCollessSubSackin 5 = -10 := by decide
example : (fullyBalancedDrawing () 3).subtreeProfile = (8, 12, 12) := rfl
example : (plugSubtree [(false, cherry), (true, tip)] three).subtreeProfile = (6, 12, 6) := rfl
-- The explicit echelon construction chooses 4:1 at five leaves, not 3:2.
example : echelonTree ⟨5, by decide⟩ = node four tip := by
  have one : echelonTree ⟨1, by decide⟩ = tip := (echelonTree_unfold _).trans rfl
  calc
    echelonTree ⟨5, by decide⟩ = node four (echelonTree ⟨1, by decide⟩) :=
      (echelonTree_unfold _).trans rfl
    _ = node four tip := congrArg (node four) one
