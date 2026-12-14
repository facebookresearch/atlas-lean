/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.MatroidIndependenceInputCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.MatroidIndependenceInputCertificates

import Mathlib.Combinatorics.Matroid.Constructions
open MatroidProbe
example (X : Finset Bool) : Cert (Matroid.freeOn Set.univ) X ∅ := by
  intro Y _; exact iff_of_true (Matroid.freeOn_indep_iff.mpr (Set.subset_univ _))
    (Matroid.freeOn_indep_iff.mpr (Set.subset_univ _))

example : Cert (Matroid.loopyOn Set.univ) ({true} : Finset Bool) {true} := by
  intro Y same; simp only [Matroid.loopyOn_indep_iff]; apply iff_of_false _ (by simp)
  intro e; have has : true ∈ Y := by
    have m : true ∈ Y ∩ {true} := same ▸ (by decide)
    exact (Finset.mem_inter.mp m).1
  exact Set.notMem_empty true (e ▸ (show true ∈ (Y : Set Bool) from has))
