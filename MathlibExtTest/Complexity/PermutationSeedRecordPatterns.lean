/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.PermutationSeedRecordPatterns
public meta import MathlibExt.Complexity.PermutationSeedRecordPatterns

open SeedRecords
#guard record (Equiv.refl (Fin 3)) 2
#guard !(record (Equiv.refl (Fin 3)) 0)
example : (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) =>
    ∀ i, decide (record p i=decide (i.val≥2))=true)).card=6 := by
  exact (patterns 4 (fun i b => decide (b=decide (i.val≥2)))).trans (by decide)
example : (Finset.univ.filter (fun p : Equiv.Perm (Fin 3) =>
    ∀ i, decide (i.val≠2 ∨ record p i=false)=true)).card=0 := by
  exact (patterns 3 (fun i b => decide (i.val≠2 ∨ b=false))).trans (by decide)
