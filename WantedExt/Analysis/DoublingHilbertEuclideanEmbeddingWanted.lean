/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Doubling spaces in Hilbert space vs finite-dimensional Euclidean space

AimPL, Mapping theory in metric spaces, Embeddings, Problem 2.4: if a doubling space admits a
bi-Lipschitz embedding into Hilbert space, does it admit one into some finite-dimensional
Euclidean space?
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

/-! AimPL: Mapping theory in metric spaces (AIM workshop, January 2012), Section 2
(Embeddings), Problem 2.4, <http://aimpl.org/mappingmetric/2/>: "Suppose that X is a doubling
space which admits a bi-Lipschitz embedding into Hilbert space. Does X necessarily admit a
bi-Lipschitz embedding into some finite-dimensional Euclidean space?" The list adds: "This is a
well known open problem, asked for instance by Naor and Neiman."

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AIM-ANALYSIS-0114`), CC BY 4.0. -/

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

/-- The Lang–Plaut question as a statement (AimPL Problem 2.4's form): every metric space that is
doubling and admits a bi-Lipschitz embedding into a real Hilbert space admits one into
`EuclideanSpace ℝ (Fin n)` for some `n`. -/
def conjecture : Prop :=
  ∀ (X : Type*) [MetricSpace X] (H : Type*) [NormedAddCommGroup H]
    [Inner ℝ H] [InnerProductSpace ℝ H] [CompleteSpace H],
    IsDoublingSpace X → AdmitsBiLipschitzEmbedding X H →
      ∃ (n : ℕ), AdmitsBiLipschitzEmbedding X (EuclideanSpace ℝ (Fin n))

/--
The negation of `conjecture`, as a statement: not every metric space `X` that is doubling
(`IsDoublingSpace X`: for some `N`, every closed ball of radius `2 * r` with `r > 0` is covered by
at most `N` closed balls of radius `r` centred in `X`) and admits a bi-Lipschitz embedding into some
complete real inner product space `H` (`AdmitsBiLipschitzEmbedding X H`: some `f : X → H` and
`K ≥ 1` with `f` both `K`-Lipschitz and `K`-antilipschitz) admits a bi-Lipschitz embedding into
`EuclideanSpace ℝ (Fin n)` for some `n`.

Lang and Plaut (2001, Question 2.4) asked: "Does every doubling subset of a Hilbert space admit a
bilipschitz embedding into some Euclidean space?" Lafforgue and Naor (2014; arXiv v1, §1) wrote that
"the Lang-Plaut question remains open", and Naor (ICM 2018, Question 41; arXiv:1809.02376v1)
restated it. OpenAI's preprint "A doubling Hilbert subset with no finite-dimensional bi-Lipschitz
embedding" (OpenAI Math Release, 25 September 2026; unrefereed) states in its abstract that it
"answers the Lang–Plaut problem negatively, even for compact subsets of Hilbert space".

Source: U. Lang and C. Plaut, Bilipschitz embeddings of metric spaces into space forms, Geom.
Dedicata 87(1-3) (2001), 285–307, Question 2.4, https://doi.org/10.1023/A:1012093209450; V.
Lafforgue and A. Naor, A doubling subset of L_p for p > 2 that is inherently infinite dimensional,
Geom. Dedicata 172(1) (2014), 387–398, §1, https://doi.org/10.1007/s10711-013-9924-4 (quoted from
arXiv:1308.4554v1, §1); A. Naor, Metric dimension reduction: a snapshot of the Ribe program,
Proceedings of the ICM 2018, Vol. 1 (2019), 759–837, Question 41,
https://doi.org/10.1142/9789813272880_0029 (read in arXiv:1809.02376v1); AimPL: Mapping theory in
metric spaces, Problem 2.4, http://aimpl.org/mappingmetric/2/.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.DoublingHilbertEuclideanEmbeddingWanted
