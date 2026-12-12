/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Pushing probability measures forward along an embedding

For separable metrizable spaces `X` and `Y` with their Borel σ-algebras and a topological
embedding `φ : X → Y`, pushing forward along `φ` embeds `ProbabilityMeasure X` into
`ProbabilityMeasure Y`, both with the topology of convergence in distribution.

## Main results

* `MeasureTheory.ProbabilityMeasure.isEmbedding_map`: the pushforward along an embedding is an
  embedding.

## Relation to Mathlib

Mathlib's `MeasureTheory.FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure`
is the case of a closed embedding into a normal space, for finite measures. Here the image of the
embedding need not be closed.

## References

* D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
  Academic Press, 1978, Section 7.4, Lemma 7.10.
-/

@[expose] public section

open Filter Topology TopologicalSpace

namespace MeasureTheory.ProbabilityMeasure

/-- **Pushing probability measures forward along an embedding.** Let $X$ and $Y$ be separable
metrizable spaces with their Borel σ-algebras, and let $\varphi : X \to Y$ be an embedding, that
is, a homeomorphism of $X$ onto the subspace $\varphi(X)$ of $Y$. Give the sets $\mathcal P(X)$
and $\mathcal P(Y)$ of probability measures the weak topology, the weakest topology for which
$p \mapsto \int f \, dp$ is continuous for every bounded continuous real function $f$ (the
topology of convergence in distribution). Then the map $\psi : \mathcal P(X) \to \mathcal P(Y)$
that pushes a probability measure $p$ forward along $\varphi$, so that
$\psi(p)(B) = p(\varphi^{-1}(B))$ for every Borel set $B \subseteq Y$, is an embedding: it is
injective and a homeomorphism of $\mathcal P(X)$ onto its image. The separability and
metrizability of $X$ are part of the setting; the proof does not use them.
Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978, Section 7.4, Lemma 7.10, https://web.mit.edu/dimitrib/www/soc.html (the
version read), stated there with sequences. -/
theorem isEmbedding_map {X Y : Type*} [TopologicalSpace X] [_hXsep : SeparableSpace X]
    [_hXmet : MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → Y} (hφ : IsEmbedding φ) :
    IsEmbedding (fun p : ProbabilityMeasure X ↦ p.map φ) := by
  let : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric Y
  -- Every open set of `X` is the preimage of an open set of `Y`, whose measure under the
  -- pushforward is that of the preimage.
  have hopen : ∀ G : Set X, IsOpen G → ∃ B : Set Y, IsOpen B ∧ φ ⁻¹' B = G :=
    fun G hG ↦ hφ.isInducing.isOpen_iff.mp hG
  have hmap : ∀ (p : ProbabilityMeasure X) {B : Set Y}, IsOpen B →
      (p.map φ : Measure Y) B = (p : Measure X) (φ ⁻¹' B) :=
    fun p B hB ↦ p.map_apply' hφ.continuous.measurable.aemeasurable hB.measurableSet
  refine ⟨isInducing_iff_nhds.mpr fun p ↦ le_antisymm ?_ ?_, fun p₁ p₂ h ↦ ?_⟩
  · exact ((continuous_map hφ.continuous).tendsto p).le_comap
  · -- Along the countably generated filter pulled back from the neighbourhoods of the image,
    -- the portmanteau lower bounds on open sets of `Y` give those on open sets of `X`.
    refine tendsto_id'.mp (tendsto_of_forall_isOpen_le_liminf' fun G hG ↦ ?_)
    obtain ⟨B, hB, rfl⟩ := hopen G hG
    have hlim : Tendsto (fun q : ProbabilityMeasure X ↦ q.map φ)
        (comap (fun q : ProbabilityMeasure X ↦ q.map φ) (𝓝 (p.map φ))) (𝓝 (p.map φ)) :=
      tendsto_comap
    simpa only [hmap _ hB, id_eq] using le_liminf_measure_open_of_tendsto hlim hB
  · -- The open sets form a π-system generating the Borel σ-algebra of `X`.
    refine toMeasure_injective (ext_of_generate_finite {s | IsOpen s}
      (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen (fun G hG ↦ ?_) (by simp))
    obtain ⟨B, hB, rfl⟩ := hopen G hG
    rw [← hmap p₁ hB, ← hmap p₂ hB]
    exact congrArg (fun q : ProbabilityMeasure Y ↦ (q : Measure Y) B) h

end MeasureTheory.ProbabilityMeasure
