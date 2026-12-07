/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Doubling spaces in Hilbert space vs finite-dimensional Euclidean space

`AIM-ANALYSIS-0114` (AIM Mapping theory in metric spaces, Embeddings, item
2.4): if a doubling space admits a bi-Lipschitz embedding into Hilbert
space, does it admit one into some finite-dimensional Euclidean space?
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.DoublingHilbertEuclideanEmbeddingWanted

/-! UnsolvedMath record `AIM-ANALYSIS-0114` (AIM Problem Lists, Mapping
theory in metric spaces, Embeddings, item 2.4,
<http://aimpl.org/mappingmetric/2/>). Well-known open problem (Naor,
Neiman; Lang-Plaut; Naor ICM 2018 Question 41). -/

/-- Doubling metric spaces via uniform closed-ball coverings: every ball
of radius `2 * r` is covered by at most `N` balls of radius `r`. -/
def IsDoublingSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ N : ℕ, ∀ (x : X) (r : ℝ), 0 < r →
    ∃ (t : Finset X), t.card ≤ N ∧
      ∀ y ∈ Metric.closedBall x (2 * r), ∃ z ∈ t, y ∈ Metric.closedBall z r

/-- Bi-Lipschitz embeddability with constant `K ≥ 1`: `LipschitzWith`
bounds `dist ∘ f` above by `K * dist`, while `AntilipschitzWith K`
bounds `dist` above by `K * dist ∘ f`, i.e. the lower bound
`(1/K) * dist ≤ dist ∘ f`. -/
def AdmitsBiLipschitzEmbedding (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] : Prop :=
  ∃ (f : X → Y) (K : NNReal),
    1 ≤ K ∧ LipschitzWith K f ∧ AntilipschitzWith K f

/-- Doubling plus bi-Lipschitz embeddability into a real Hilbert space
implies bi-Lipschitz embeddability into `EuclideanSpace ℝ (Fin n)` for
some `n`. -/
def conjecture : Prop :=
  ∀ (X : Type*) [MetricSpace X] (H : Type*) [NormedAddCommGroup H]
    [Inner ℝ H] [InnerProductSpace ℝ H] [CompleteSpace H],
    IsDoublingSpace X → AdmitsBiLipschitzEmbedding X H →
      ∃ (n : ℕ), AdmitsBiLipschitzEmbedding X (EuclideanSpace ℝ (Fin n))

/--
Claimed not to hold (unrefereed): Lean counterexample refutes the target after a routine doubling-constant
conversion. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: OpenAI, A doubling Hilbert subset with no finite-dimensional
bi-Lipschitz embedding (preprint, Sep 25 2026; family 098),
https://raw.githubusercontent.com/openai/math/main/preprints/A-doubling-Hilbert-subset-with-no-finite-dimensional-bi-Lipschitz-embedding-September-25-2026/main.pdf;
Published Lean statement and solution interface for DoublingHilbertEuclideanEmbedding,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/DoublingHilbert.lean;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Analysis/DoublingHilbertEuclideanEmbedding`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.DoublingHilbertEuclideanEmbeddingWanted
