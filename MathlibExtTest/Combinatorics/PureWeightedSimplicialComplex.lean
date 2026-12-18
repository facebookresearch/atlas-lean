/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PureWeightedSimplicialComplex
import Mathlib.Tactic.NormNum

/-!
# Tests for induced face distributions

These tests apply
`MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted.faceDistribution_isWeighting`
to two overlapping edges with top masses `1/3` and `2/3`. They check the empty-face endpoint,
vertex probabilities, the top endpoint, and vanishing outside the complex.

Sources:
I. Oppenheim, "Local spectral expansion approach to high dimensional expanders Part I:
Descent of spectral gaps", Discrete & Computational Geometry 59 (2018) 293-330,
arXiv:1709.04431.
I. Dinur, T. Kaufman, "High dimensional expanders imply agreement expanders", FOCS (2017),
ECCC TR17-089.
A. Lubotzky, "High dimensional expanders", Proceedings of the ICM (2018), arXiv:1712.02526.
-/

namespace MathlibExtTest.Combinatorics.PureWeightedSimplicialComplex

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted
open scoped BigOperators

private def twoEdges : Finset (Finset ℕ) :=
  ({0, 1} : Finset ℕ).powerset ∪ ({1, 2} : Finset ℕ).powerset

private noncomputable def topWeights (σ : Finset ℕ) : ℝ :=
  if σ = {0, 1} then 1 / 3 else if σ = {1, 2} then 2 / 3 else 0

private theorem twoEdges_isPure : IsPure twoEdges 1 := by
  constructor
  · intro σ hσ τ hτσ
    simp only [twoEdges, Finset.mem_union, Finset.mem_powerset] at hσ ⊢
    exact hσ.elim (fun h => Or.inl (hτσ.trans h)) (fun h => Or.inr (hτσ.trans h))
  · intro σ hσ
    simp only [twoEdges, Finset.mem_union, Finset.mem_powerset] at hσ
    rcases hσ with hσ | hσ
    · exact ⟨{0, 1}, by decide +kernel, hσ⟩
    · exact ⟨{1, 2}, by decide +kernel, hσ⟩

private theorem topFaces : facesOfCard twoEdges 2 = {{0, 1}, {1, 2}} := by
  decide +kernel

private theorem edges_ne : ({0, 1} : Finset ℕ) ≠ {1, 2} := by
  decide +kernel

private theorem topWeights_isWeighting : IsWeighting twoEdges 2 topWeights := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    have h01 : σ ≠ {0, 1} := by
      intro h
      apply hσ
      simp [topFaces, h]
    have h12 : σ ≠ {1, 2} := by
      intro h
      apply hσ
      simp [topFaces, h]
    simp [topWeights, h01, h12]
  · intro σ hσ
    rw [topFaces] at hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl <;>
      norm_num [topWeights, edges_ne, Ne.symm edges_ne]
  · rw [topFaces]
    norm_num [topWeights, edges_ne, Ne.symm edges_ne, Finset.sum_insert]

private theorem induced_isWeighting (k : ℕ) (hk : k ≤ 2) :
    IsWeighting twoEdges k (faceDistribution twoEdges 1 k topWeights) :=
  faceDistribution_isWeighting twoEdges 1 k topWeights twoEdges_isPure
    topWeights_isWeighting hk

private theorem allFaces : twoEdges = {∅, {0}, {1}, {2}, {0, 1}, {1, 2}} := by
  decide +kernel

example : faceDistribution twoEdges 1 0 topWeights ∅ = 1 := by
  have h := (induced_isWeighting 0 (by decide)).2.2
  have hfaces : facesOfCard twoEdges 0 = {∅} := by decide +kernel
  simpa only [hfaces, Finset.sum_singleton] using h

example : 0 < faceDistribution twoEdges 1 1 topWeights {1} :=
  (induced_isWeighting 1 (by decide)).2.1 {1} (by decide +kernel)

example : ∑ σ ∈ facesOfCard twoEdges 1, faceDistribution twoEdges 1 1 topWeights σ = 1 :=
  (induced_isWeighting 1 (by decide)).2.2

example : faceDistribution twoEdges 1 1 topWeights {0} = 1 / 6 ∧
    faceDistribution twoEdges 1 1 topWeights {1} = 1 / 2 ∧
    faceDistribution twoEdges 1 1 topWeights {2} = 1 / 3 := by
  norm_num [faceDistribution, topFaces, facesOfCard, allFaces, topWeights,
    Finset.subset_iff, Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert,
    edges_ne, Ne.symm edges_ne]

example : 0 < faceDistribution twoEdges 1 2 topWeights {1, 2} :=
  (induced_isWeighting 2 (by decide)).2.1 {1, 2} (by decide +kernel)

example : faceDistribution twoEdges 1 2 topWeights {0, 1} = 1 / 3 ∧
    faceDistribution twoEdges 1 2 topWeights {1, 2} = 2 / 3 := by
  norm_num [faceDistribution, topFaces, facesOfCard, allFaces, topWeights,
    Finset.subset_iff, Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert,
    edges_ne, Ne.symm edges_ne]

example : faceDistribution twoEdges 1 1 topWeights {3} = 0 :=
  (induced_isWeighting 1 (by decide)).1 {3} (by decide +kernel)

end MathlibExtTest.Combinatorics.PureWeightedSimplicialComplex
