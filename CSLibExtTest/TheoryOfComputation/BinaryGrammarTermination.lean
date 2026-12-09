/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.BinaryGrammarTermination

/-!
# Tests for binary grammar termination

The combined theorem is used on nontrivial finite trees and depth cutoffs, in the
subcritical, critical, and supercritical regimes, and at the two-thirds half-half case.

Source: M375T/M396C: Topics in Complex Networks, Lecture 3 notes, University of Texas at
Austin, Theorem 3.1.
-/

@[expose] public section

namespace CSLibExtTest.TheoryOfComputation.BinaryGrammarTermination

open Cslib.Language Cslib.BinaryGrammarTerminationWanted
open MeasureTheory Filter Topology

private theorem subcritical_trees_and_depths :
    BinaryTreeAddressLaw.law (1 / 3) (by norm_num) (by norm_num)
        (treeCylinder (.node .leaf .leaf)) = ENNReal.ofReal (4 / 27) ∧
      BinaryTreeAddressLaw.law (1 / 3) (by norm_num) (by norm_num)
        (treeCylinder (.node .leaf (.node .leaf .leaf))) = ENNReal.ofReal (8 / 243) ∧
      BinaryTreeAddressLaw.law (1 / 3) (by norm_num) (by norm_num)
        (treeCylinder (.node (.node .leaf .leaf) .leaf)) = ENNReal.ofReal (8 / 243) ∧
      ((CGTree.node .leaf (.node .leaf .leaf)).leafAddresses []).card =
        ((CGTree.node .leaf (.node .leaf .leaf)).branchAddresses []).card + 1 ∧
      Disjoint (treeCylinder (.node .leaf (.node .leaf .leaf)))
        (treeCylinder (.node (.node .leaf .leaf) .leaf)) ∧
      terminationByDepth 2 = ⋃ t ∈ cgTrees 2, treeCylinder t ∧
      (↑(cgTrees 3) : Set CGTree).PairwiseDisjoint treeCylinder ∧
      BinaryTreeAddressLaw.law (1 / 3) (by norm_num) (by norm_num)
        (terminationByDepth 0) = 0 ∧
      BinaryTreeAddressLaw.law (1 / 3) (by norm_num) (by norm_num)
        (terminationByDepth 1) = ENNReal.ofReal (2 / 3) ∧
      BinaryTreeAddressLaw.law (1 / 3) (by norm_num) (by norm_num)
        (terminationByDepth 2) = ENNReal.ofReal (22 / 27) ∧
      cgTotal (1 / 3) (1 - 1 / 3) 3 = 1942 / 2187 ∧
      MeasurableSet (terminationByDepth 2) ∧
      terminationByDepth 1 ⊆ terminationByDepth 2 ∧
      MeasurableSet eventualTermination ∧
      Tendsto (fun h => BinaryTreeAddressLaw.law (1 / 3) (by norm_num) (by norm_num)
        (terminationByDepth h)) atTop (𝓝 1) ∧
      IsLeast {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ s = 1 - 1 / 3 + 1 / 3 * s ^ 2} 1 := by
  obtain ⟨hmass, hcount, hdisjoint, hpartition, hpairwise, hdepth, hzero, hrec,
    hmeasurable, hmonotone, hevent, hlimit, hleast, hsubcritical, -, -⟩ :=
    binary_grammar_termination_probability (p := 1 / 3) (by norm_num) (by norm_num)
  have htotal1 : cgTotal (1 / 3) (1 - 1 / 3) 1 = 2 / 3 := by
    rw [hrec 0, hzero]
    norm_num
  have htotal2 : cgTotal (1 / 3) (1 - 1 / 3) 2 = 22 / 27 := by
    rw [hrec 1, htotal1]
    norm_num
  have heq := hsubcritical (by norm_num)
  refine ⟨?_, ?_, ?_, hcount _, hdisjoint _ _ (by decide), hpartition 2, hpairwise 3,
    ?_, ?_, ?_, ?_, hmeasurable 2, hmonotone (by decide), hevent, ?_, ?_⟩
  · rw [hmass]
    norm_num [CGTree.branchAddresses, CGTree.leafAddresses]
  · rw [hmass]
    norm_num [CGTree.branchAddresses, CGTree.leafAddresses]
  · rw [hmass]
    norm_num [CGTree.branchAddresses, CGTree.leafAddresses]
  · rw [hdepth 0, hzero]
    norm_num
  · rw [hdepth 1, htotal1]
  · rw [hdepth 2, htotal2]
  · rw [hrec 2, htotal2]
    norm_num
  · simpa only [heq] using hlimit
  · simpa only [heq, ENNReal.toReal_one] using hleast

private theorem critical_limit_exceeds_depth_two :
    BinaryTreeAddressLaw.law (1 / 2) (by norm_num) (by norm_num) eventualTermination = 1 ∧
      BinaryTreeAddressLaw.law (1 / 2) (by norm_num) (by norm_num)
        (terminationByDepth 2) = ENNReal.ofReal (5 / 8) ∧
      BinaryTreeAddressLaw.law (1 / 2) (by norm_num) (by norm_num)
        (terminationByDepth 2) <
        BinaryTreeAddressLaw.law (1 / 2) (by norm_num) (by norm_num) eventualTermination := by
  obtain ⟨-, -, -, -, -, hdepth, hzero, hrec, -, -, -, -, -, hcritical, -, -⟩ :=
    binary_grammar_termination_probability (p := 1 / 2) (by norm_num) (by norm_num)
  have htotal1 : cgTotal (1 / 2) (1 - 1 / 2) 1 = 1 / 2 := by
    rw [hrec 0, hzero]
    norm_num
  have htotal2 : cgTotal (1 / 2) (1 - 1 / 2) 2 = 5 / 8 := by
    rw [hrec 1, htotal1]
    norm_num
  have heq := hcritical (by norm_num)
  have hcut := hdepth 2
  rw [htotal2] at hcut
  refine ⟨heq, hcut, ?_⟩
  rw [hcut, heq]
  norm_num

private theorem supercritical_smaller_root :
    BinaryTreeAddressLaw.law (4 / 5) (by norm_num) (by norm_num) eventualTermination =
        ENNReal.ofReal (1 / 4) ∧
      IsLeast {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ s = 1 - 4 / 5 + 4 / 5 * s ^ 2} (1 / 4) ∧
      (1 : ℝ) ∈ {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ s = 1 - 4 / 5 + 4 / 5 * s ^ 2} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hleast, -, hsupercritical, -⟩ :=
    binary_grammar_termination_probability (p := 4 / 5) (by norm_num) (by norm_num)
  have heq := hsupercritical (by norm_num)
  norm_num at heq
  refine ⟨heq, ?_, ?_⟩
  · simpa only [heq, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] using hleast
  · norm_num [Set.mem_Icc]

private theorem two_thirds_half_half :
    (BinaryTreeAddressLaw.law (2 / 3) (by norm_num) (by norm_num)
      eventualTermination).toReal = 1 / 2 ∧
      (BinaryTreeAddressLaw.law (2 / 3) (by norm_num) (by norm_num)
        eventualTerminationᶜ).toReal = 1 / 2 ∧
      BinaryTreeAddressLaw.law (2 / 3) (by norm_num) (by norm_num)
        eventualTermination ≠ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhalf⟩ :=
    binary_grammar_termination_probability (p := 2 / 3) (by norm_num) (by norm_num)
  obtain ⟨ht, hn⟩ := hhalf rfl
  refine ⟨ht, hn, ?_⟩
  intro heq
  rw [heq, ENNReal.toReal_one] at ht
  norm_num at ht

end CSLibExtTest.TheoryOfComputation.BinaryGrammarTermination
