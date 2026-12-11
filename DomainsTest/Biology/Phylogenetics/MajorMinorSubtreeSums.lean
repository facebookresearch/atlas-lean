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

example : (node four tip).profileVisits = 9 := rfl
example : minCollessSubSackin 0 = 0 ∧ minCollessSubSackin 5 = -10 := by decide
example : (fullyBalancedDrawing () 3).subtreeProfile = (8, 12, 12) := rfl
example : (plugSubtree [(false, cherry), (true, tip)] three).subtreeProfile = (6, 12, 6) := rfl
example : ((echelonTree ⟨5, by decide⟩).minorSum : ℤ) = 5 := by
  have h := echelonTree_optimal ⟨5, by decide⟩
  have eq := (colless_sub_sackin_bound (echelonTree ⟨5, by decide⟩)).2.2
  obtain ⟨u, hu, eu⟩ := eq
  have lo := (colless_sub_sackin_bound (echelonTree ⟨5, by decide⟩)).1
  have hi := h.2.1 u hu
  rw [h.1] at eu lo
  have e : minCollessSubSackin 5 = -10 := by decide
  rw [e] at eu lo
  have hd := (subtreeSum_differences (echelonTree ⟨5, by decide⟩)).2.1
  omega
