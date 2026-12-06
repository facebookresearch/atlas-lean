/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Hoeffding threshold for clustering markers into linkage groups -/

@[expose] public section

namespace WantedExt.Biology.LinkageGroupThresholdWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The recombinant indicator for an individual is one exactly when the two genotypes differ. -/
def recombinantIndicator {Ω M : Type*} {n : ℕ} (g : M → Ω → Fin n → Bool)
    (i j : M) : Fin n → Ω → ℕ :=
  fun k ω => if g i ω k = g j ω k then 0 else 1

/-- Retain exactly the edges whose Hamming weight is strictly below the threshold. -/
def cutGraph {M : Type*} {n : ℕ} (g : M → Fin n → Bool) (T : SimpleGraph M)
    (δ : ℝ) : SimpleGraph M where
  Adj i j := T.Adj i j ∧ (hammingDist (g i) (g j) : ℝ) < δ
  symm := by
    constructor
    intro i j h
    exact ⟨T.adj_symm h.1, by simpa only [hammingDist_comm] using h.2⟩
  loopless := by
    constructor
    intro i h
    exact T.irrefl h.1

/-- Total Hamming weight, dividing the sum over ordered adjacent pairs by two. -/
noncomputable def totalWeight {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) (T : SimpleGraph M) : ℝ := by
  classical
  exact (∑ i, ∑ j, if T.Adj i j then (hammingDist (g i) (g j) : ℝ) else 0) / 2

/-- A spanning tree of the complete marker graph minimizing total Hamming weight. -/
def IsMinimumSpanningTree {M : Type*} [Fintype M] {n : ℕ}
    (g : M → Fin n → Bool) (T : SimpleGraph M) : Prop :=
  T.IsTree ∧ ∀ S : SimpleGraph M, S.IsTree → totalWeight g T ≤ totalWeight g S

/-- In a doubled-haploid population, the different-linkage-group model consists of independent
Bernoulli-half recombinant indicators. `HasLaw` includes almost-everywhere measurability.
The recombinant count is the Hamming distance of the two Boolean genotype rows and has the
binomial law with parameters `n` and `1/2`. For `0 ≤ δ < n/2`, its non-strict lower tail is at
most `exp (-2 * (n/2 - δ)^2 / n)`. If a positive error tolerance satisfies the logarithmic
calibration equation, the strict retained-edge event has probability at most that tolerance.
The admissible threshold implies a positive population size; no threshold existence is asserted.

For a finite set of markers, clustering takes connected components after deleting edges of
weight at least `δ`. Cutting any minimum spanning tree at the same threshold gives the same
partition. This is a pairwise error guarantee, with no assertion of perfect linkage recovery.

Source: Y. Wu, P. R. Bhat, T. J. Close and S. Lonardi, "Efficient and accurate construction of
genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008),
e1000212, Materials and Methods (clustering markers into linkage groups) and Supplementary
Text S1, Theorem 1, https://doi.org/10.1371/journal.pgen.1000212. -/
public theorem_wanted hoeffding_linkage_threshold {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (g : M → Ω → Fin n → Bool) (i j : M)
    (h_indep : iIndepFun (recombinantIndicator g i j) μ)
    (h_bernoulli : ∀ k : Fin n, HasLaw (recombinantIndicator g i j k)
      (bernoulliMeasure (1 : ℕ) 0 ⟨1 / 2, by norm_num⟩) μ)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδn : δ < (n : ℝ) / 2) :
    HasLaw (fun ω => hammingDist (g i ω) (g j ω))
      (binomial n ⟨1 / 2, by norm_num⟩) μ ∧
    μ.real {ω | (hammingDist (g i ω) (g j ω) : ℝ) ≤ δ} ≤
      Real.exp (-2 * ((n : ℝ) / 2 - δ) ^ 2 / n) ∧
    (∀ ε : ℝ, 0 < ε → -2 * ((n : ℝ) / 2 - δ) ^ 2 / n = Real.log ε →
      μ.real {ω | (hammingDist (g i ω) (g j ω) : ℝ) < δ} ≤ ε) ∧
    (∀ (ω : Ω) (T : SimpleGraph M), IsMinimumSpanningTree (fun a => g a ω) T →
      ∀ a b : M,
        ((cutGraph (fun c => g c ω) (⊤ : SimpleGraph M) δ).connectedComponentMk a =
          (cutGraph (fun c => g c ω) (⊤ : SimpleGraph M) δ).connectedComponentMk b) ↔
        ((cutGraph (fun c => g c ω) T δ).connectedComponentMk a =
          (cutGraph (fun c => g c ω) T δ).connectedComponentMk b))

end WantedExt.Biology.LinkageGroupThresholdWanted
