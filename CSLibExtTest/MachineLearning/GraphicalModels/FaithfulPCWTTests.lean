/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.FaithfulPCWT

/-!
# Tests for positive laws faithful to a DAG

A positive law faithful to a DAG satisfies the composition and weak transitivity laws of block
conditional independence, here in the form `IsCWT` states them.
-/

namespace Cslib.MachineLearning.FaithfulPCWTTests

open MeasureTheory MathlibExt.Probability.RecursiveIndependence
  Cslib.MachineLearning.GraphicalModels

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]

example (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (E i))
    [∀ i, SigmaFinite (ν i)] (h₁ : μ ≪ Measure.pi ν) (h₂ : Measure.pi ν ≪ μ) (G : Digraph V)
    (hG : G.IsAcyclic) (hf : ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      (BlockCI μ A B S ↔ DSeparated G (A : Set V) (B : Set V) S))
    (A B C S : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C) (hAS : Disjoint A S)
    (hBC : Disjoint B C) (hBS : Disjoint B S) (hCS : Disjoint C S)
    (hB : BlockCI μ A B S) (hC : BlockCI μ A C S) : BlockCI μ A (B ∪ C) S :=
  (isPCWT_of_faithful μ ν h₁ h₂ G hG hf).2.2.composition A B C S hAB hAC hAS hBC hBS hCS hB hC

example (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (E i))
    [∀ i, SigmaFinite (ν i)] (h₁ : μ ≪ Measure.pi ν) (h₂ : Measure.pi ν ≪ μ) (G : Digraph V)
    (hG : G.IsAcyclic) (hf : ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      (BlockCI μ A B S ↔ DSeparated G (A : Set V) (B : Set V) S))
    (A B S : Finset V) (k : V) (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hkA : k ∉ A) (hkB : k ∉ B) (hkS : k ∉ S) (h : BlockCI μ A B S)
    (hk : BlockCI μ A B (insert k S)) : BlockCI μ A {k} S ∨ BlockCI μ {k} B S :=
  (isPCWT_of_faithful μ ν h₁ h₂ G hG hf).2.2.weakTransitivity A B S k hAB hAS hBS hkA hkB hkS h hk

end Cslib.MachineLearning.FaithfulPCWTTests
