/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.ProbabilisticTermination

/-!
# Termination probability of the binary branching grammar from tree cylinders

The statement is registered here as a `theorem_wanted`. The sample space
`Cslib.Language.BinaryTreeAddressLaw.Ω`, the independent product law
`Cslib.Language.BinaryTreeAddressLaw.law`, the finite-tree cylinders
`Cslib.Language.treeCylinder`, the bounded-depth termination events
`Cslib.Language.terminationByDepth`, eventual termination
`Cslib.Language.eventualTermination`, and the cutoff totals
`Cslib.Language.cgTotal` are proved in `CSLibExt`, together with the
cylinder-mass, disjointness, partition, recursion, monotonicity, limit,
least-fixed-point, and closed-form lemmas this statement combines. The power
form `p ^ i * (1 - p) ^ ℓ` with `ℓ = i + 1`, and the single combined page
statement, are left as a `theorem_wanted`.
-/

@[expose] public section

namespace Cslib.BinaryGrammarTerminationWanted

open Cslib.Language
open MeasureTheory Filter Topology

/-- Termination probability of the binary branching grammar `S → SS` (probability `p`)
or `S → a` (probability `1 - p`): each finite derivation tree's cylinder has probability
`p ^ i * (1 - p) ^ ℓ` with `ℓ = i + 1` leaves for `i` internal nodes; distinct trees have
disjoint cylinders; terminating within depth `h` is the finite disjoint union of the
cylinders of the trees of depth at most `h`, and the termination events are measurable and
increase; their probabilities satisfy `q 0 = 0` and `q (h + 1) = (1 - p) + p * (q h) ^ 2`
and converge to the termination probability, which is the least root in `[0, 1]` of
`q = (1 - p) + p * q ^ 2`, equal to `1` for `p ≤ 1 / 2` and to `(1 - p) / p` for
`p > 1 / 2`; for `p = 2 / 3` termination and nontermination both have probability `1 / 2`.
Source: M375T/M396C: Topics in Complex Networks, Lecture 3 notes, University of Texas at
Austin, Theorem 3.1. -/
public theorem_wanted binary_grammar_termination_probability {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∀ t : CGTree, BinaryTreeAddressLaw.law p hp0 hp1 (treeCylinder t) =
      ENNReal.ofReal (p ^ (t.branchAddresses []).card * (1 - p) ^ (t.leafAddresses []).card)) ∧
      (∀ t : CGTree, (t.leafAddresses []).card = (t.branchAddresses []).card + 1) ∧
      (∀ t₁ t₂ : CGTree, t₁ ≠ t₂ → Disjoint (treeCylinder t₁) (treeCylinder t₂)) ∧
      (∀ h : ℕ, terminationByDepth h = ⋃ t ∈ cgTrees h, treeCylinder t) ∧
      (∀ h : ℕ, (↑(cgTrees h) : Set CGTree).PairwiseDisjoint treeCylinder) ∧
      (∀ h : ℕ, BinaryTreeAddressLaw.law p hp0 hp1 (terminationByDepth h) =
        ENNReal.ofReal (cgTotal p (1 - p) h)) ∧
      cgTotal p (1 - p) 0 = 0 ∧
      (∀ h : ℕ, cgTotal p (1 - p) (h + 1) = (1 - p) + p * (cgTotal p (1 - p) h) ^ 2) ∧
      (∀ h : ℕ, MeasurableSet (terminationByDepth h)) ∧
      Monotone terminationByDepth ∧
      MeasurableSet eventualTermination ∧
      Tendsto (fun h => BinaryTreeAddressLaw.law p hp0 hp1 (terminationByDepth h)) atTop
        (𝓝 (BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination)) ∧
      IsLeast {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ s = 1 - p + p * s ^ 2}
        (BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination).toReal ∧
      (p ≤ 1 / 2 → BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination = 1) ∧
      (1 / 2 < p → BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination =
        ENNReal.ofReal ((1 - p) / p)) ∧
      (p = 2 / 3 → (BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination).toReal = 1 / 2 ∧
        (BinaryTreeAddressLaw.law p hp0 hp1 eventualTerminationᶜ).toReal = 1 / 2)

end Cslib.BinaryGrammarTerminationWanted
