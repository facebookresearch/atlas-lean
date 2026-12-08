/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import CSLibExt.Biology.PreSpeciationMutations

/-! # Expected pre-speciation mutations on a duplication–speciation tree -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.PreSpeciationMutationsWanted

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.Parsimony
open Tree

/-- The fixed-leaf Fitch count is the minimum Sankoff cost over root states on the F-tree. -/
theorem fTree_fitch_score_eq (σ : Fin 4 → Nucleotide) :
    ((fitch σ fTree).2 : WithTop ℕ) = Finset.univ.inf (sankoff σ fTree) :=
  fitch_score_eq σ fTree (by simp [fTree, IsUnitCost])

end WantedExt.Biology.PreSpeciationMutationsWanted
