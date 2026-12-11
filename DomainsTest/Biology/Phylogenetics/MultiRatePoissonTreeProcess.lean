/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MultiRatePoissonTreeProcess
import Mathlib.Tactic.NormNum

@[expose] public section

open Cslib.Bioinformatics.Phylogenetics Phylogenetics.PoissonTreeProcess

namespace MultiRatePoissonTreeProcessTest

private def cherry (x : ℝ) : BranchLengthTree Unit := .node x (.leaf ()) x (.leaf ())

private def tree : BranchLengthTree Unit := .node 1 (cherry 1) 3 (cherry 3)

private def cut : Delimitation tree := .split (.stop _) (.stop _)

example : tree.LengthsPos := by norm_num [tree, cherry, BranchLengthTree.LengthsPos]

example : (cut.blocks .multi).map Multiset.card = [2, 2, 2] := by
  simp [cut, tree, cherry, Delimitation.blocks, Delimitation.speciation, Delimitation.species,
    branchLengths]

example : (cut.blocks .single).map fittedRate = [1 / 2, 1 / 2] := by
  norm_num [cut, tree, cherry, Delimitation.blocks, Delimitation.speciation, Delimitation.species,
    branchLengths, fittedRate]

example : (cut.blocks .multi).map fittedRate = [1 / 2, 1, 1 / 3] := by
  norm_num [cut, tree, cherry, Delimitation.blocks, Delimitation.speciation, Delimitation.species,
    branchLengths, fittedRate]

example : cut.rateCount .multi = 3 ∧ cut.rateCount .single = 2 := by
  norm_num [cut, tree, cherry, Delimitation.rateCount, Delimitation.blocks, Delimitation.speciation,
    Delimitation.species, branchLengths]

example : cut.correction .multi = 6 ∧ cut.correction .single = 2 := by
  norm_num [cut, tree, cherry, Delimitation.correction, Delimitation.rateCount, Delimitation.blocks,
    Delimitation.speciation, Delimitation.species, branchLengths]

-- The root stop is a single exponential, with no fitted speciation rate.
example : (Delimitation.stop tree).rateCount .multi = 1 := by
  norm_num [tree, cherry, Delimitation.rateCount, Delimitation.blocks, Delimitation.speciation,
    Delimitation.species, branchLengths]

-- Two samples, one estimated parameter: the denominator n − K − 1 vanishes.
example : (Delimitation.stop (cherry 1)).aicc .multi = none := by
  norm_num [cherry, Delimitation.aicc, Delimitation.rateCount, Delimitation.blocks,
    Delimitation.speciation, Delimitation.species, branchLengths]

-- At a singleton tip both blocks are empty and even a noncanonical positive rate is optimal.
example : Real.log (blockLikelihood 0 7) = blockProfile 0 ∧ fittedRate 0 = 1 := by
  simp [blockLikelihood, blockProfile, fittedRate]

example : cut.splitsAt [] = true ∧ cut.splitsAt [false] = false := by decide

example : Delimitation.SplitMove (.stop tree) cut := .root

example : Delimitation.nodeSupport (T := tree) ∅ [] = 0 := by
  simp [Delimitation.nodeSupport]

example : (Delimitation.stop (cherry 1)).correctedWeight = 0 := by
  norm_num [Delimitation.correctedWeight, cherry, Delimitation.aicc, Delimitation.rateCount,
    Delimitation.blocks, Delimitation.speciation, Delimitation.species, branchLengths]

example : cut.acceptance (fun _ _ => 1) cut = 1 := by
  have h : 0 < cut.correctedWeight := by
    have hk : cut.rateCount .multi = 3 := by
      norm_num [cut, tree, cherry, Delimitation.rateCount, Delimitation.blocks,
        Delimitation.speciation, Delimitation.species, branchLengths]
    have hn : (branchLengths tree).card = 6 := by norm_num [tree, cherry, branchLengths]
    simp [Delimitation.correctedWeight, Delimitation.aicc, hk, hn, Real.exp_pos]
  simp [Delimitation.acceptance, h.ne']

end MultiRatePoissonTreeProcessTest
