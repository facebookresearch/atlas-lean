/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MultipleTreeMAFKernel

@[expose] public section

open Phylogenetics.MultipleTreeMAF SplitAgreement
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

example (T : Bool → UnrootedBinaryTree (Fin 3)) (k : ℕ) :
    FeasibleOn (fun i => sides (T i)) (Finset.univ.erase 1) k ↔
      FeasibleOn (fun i => sides (T i)) Finset.univ k := by
  apply commonCherry_reduction T 0 1 (by decide) _ k
  intro i
  have ht := mem_edgeSplits_of_mem_clusterSet (isBinaryHierarchy_clusterSet (T i) 2).1
  convert ht using 1
  decide

example : ¬ (quartet true).IsPathLeafChain [0, 1, 2, 3] :=
  quartet_chain_counterexample.2.2.2.2.2.2

example : FeasibleOn (fun i => sides (quartet i)) ({0, 1} : Finset (Fin 4)) 1 := by
  apply quartet_chain_counterexample.2.2.2.1.mono_taxa
  decide

example : ¬ FeasibleOn (fun i => sides (quartet i)) Finset.univ 1 :=
  quartet_chain_counterexample.2.2.2.2.1

end
