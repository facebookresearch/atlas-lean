/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Uniform laws under conditioning and on the region under a density

Two facts about uniform laws, which together justify the rejection method for simulating a law
with a density.

* A random variable uniform on `A`, conditioned on lying in a measurable subset `B ⊆ A`, is
  uniform on `B`.
* If `X` has density `f` on `ℝ` and `U` is uniform on `(0, 1)` and independent of `X`, then
  `(X, U f(X))` is uniform on the region `{(x, y) | 0 < y < f(x)}` under the graph of `f`
  (Mathlib's `regionBetween 0 f univ`).

The rejection algorithm itself (the acceptance probability, the law of the accepted sample and
the geometric number of trials) is not stated here;
`CSLibExt/MachineLearning/Sampling/Rejection.lean` has a discrete version.

## Main results

* `MeasureTheory.pdf.IsUniform.cond_preimage`: stability of uniform laws under conditioning.
* `MeasureTheory.pdf.isUniform_regionBetween`: the uniform law on the region under a density.

## References

* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités V, "Méthode de rejet",
  <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles are licensed
  under CC BY-NC-SA 4.0.

The results are adapted from `CDIS.isUniform_cond_preimage` and `CDIS.isUniform_subgraph` in the
archived `Atlas/CDISProbability/Code/ChapterV/Rejection.lean` at revision `58bec24aac8a` (see
`docs/provenance/cdis-probability-migration.md`); the second one used the closed region
`{(x, y) | 0 ≤ y ≤ f(x)}` and assumed `f ≥ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.pdf

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {μ : Measure E}

/-- Conditioning on `{U ∈ B}` then pushing forward by `U` is conditioning the law of `U` on `B`. -/
private lemma map_cond_preimage {U : Ω → E} (hU : AEMeasurable U P) {B : Set E}
    (hB : MeasurableSet B) : (P[|U ⁻¹' B]).map U = (P.map U)[|B] := by
  simp only [ProbabilityTheory.cond, Measure.map_apply_of_aemeasurable hU hB]
  rw [Measure.map_smul, Measure.restrict_map_of_aemeasurable hU hB]
  exact hU.restrict

/-- **Stability of uniform laws under conditioning.** Let $U : \Omega \to E$ be uniform on a
measurable set $A$ with respect to a measure $\mu$ on $E$, under a measure $P$ on $\Omega$, and
let $B \subseteq A$ be measurable, with $\mu(A) < \infty$. Then under the conditional measure
$P(\cdot \mid U \in B)$, the random variable $U$ is uniform on $B$ with respect to $\mu$. When
$\mu(B) = 0$, both laws are the zero measure. -/
theorem IsUniform.cond_preimage {U : Ω → E} {A B : Set E} (hu : IsUniform U A P μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) (hAfin : μ A ≠ ⊤) :
    IsUniform U B (P[|U ⁻¹' B]) μ where
  aemeasurable := hu.aemeasurable.mono_ac cond_absolutelyContinuous
  map_eq := by
    rw [map_cond_preimage hu.aemeasurable hB, hu.map_eq, cond_cond_eq_cond_inter' hA hB hAfin,
      inter_eq_right.2 hBA]

/-- For `c ∈ ℝ`: `c · P(U c ∈ t) = ℓ(t ∩ (0, c))` when `U` is uniform on `(0, 1)` (both sides are
`0` when `c ≤ 0`). -/
private lemma ofReal_mul_volume_preimage_mul (c : ℝ) {t : Set ℝ} (ht : MeasurableSet t) :
    ENNReal.ofReal c * volume.restrict (Ioo (0 : ℝ) 1) ((· * c) ⁻¹' t) =
      volume (t ∩ Ioo 0 c) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos hc, zero_mul, Ioo_eq_empty (not_lt.2 hc), inter_empty,
      measure_empty]
  rw [Measure.restrict_apply (measurable_mul_const c ht)]
  have hset : (· * c) ⁻¹' t ∩ Ioo 0 1 = (· * c) ⁻¹' (t ∩ Ioo 0 c) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h, h0, h1⟩
      exact ⟨h, by positivity, by nlinarith⟩
    · rintro ⟨h, h0, h1⟩
      exact ⟨h, pos_of_mul_pos_left h0 hc.le, (mul_lt_iff_lt_one_left hc).1 h1⟩
  rw [hset, Real.volume_preimage_mul_right hc.ne', ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
    abs_inv, abs_of_pos hc, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- **Uniform law on the region under a density.** Let $f : \mathbb{R} \to \mathbb{R}$ be
measurable, and let $X$ and $U$ be independent real random variables on a probability space, where
$X$ has the law with density $x \mapsto \max(f(x), 0)$ with respect to Lebesgue measure and $U$ is
uniform on $(0, 1)$. Then $(X, U f(X))$ is uniform on the region
$\{(x, y) \mid 0 < y < f(x)\}$ (`regionBetween 0 f univ`) with respect to Lebesgue measure on
$\mathbb{R}^2$. The hypotheses force this region to have area $1$, since $X$ has a law with
density $\max(f, 0)$ under a probability measure, so $f$ is a probability density when it is
nonnegative. -/
theorem isUniform_regionBetween [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : Measurable f)
    {X U : Ω → ℝ} (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hU : HasLaw U (volume.restrict (Ioo (0 : ℝ) 1)) P) (hXU : IndepFun X U P) :
    IsUniform (fun ω ↦ (X ω, U ω * f (X ω))) (regionBetween 0 f univ) P volume := by
  set μX := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν := volume.restrict (Ioo (0 : ℝ) 1)
  set T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 * f p.1) with hTdef
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.mul (hf.comp measurable_fst))
  have hR : MeasurableSet (regionBetween 0 f univ) :=
    measurableSet_regionBetween measurable_const hf MeasurableSet.univ
  have hXU' : AEMeasurable (fun ω ↦ (X ω, U ω)) P := hX.aemeasurable.prodMk hU.aemeasurable
  have hjoint : P.map (fun ω ↦ (X ω, U ω)) = μX.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).1 hXU,
      hX.map_eq, hU.map_eq]
  have hlaw : P.map (fun ω ↦ (X ω, U ω * f (X ω))) = (μX.prod ν).map T := by
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hXU']
    rfl
  have : IsProbabilityMeasure ((μX.prod ν).map T) := by
    rw [← hlaw]
    infer_instance
  -- the two measures agree on rectangles
  have hrect : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (μX.prod ν).map T (s ×ˢ t) = volume.restrict (regionBetween 0 f univ) (s ×ˢ t) := by
    intro s t hs ht
    have hst := hs.prod ht
    rw [Measure.map_apply hT hst, Measure.prod_apply (hT hst), Measure.restrict_apply hst,
      Measure.volume_eq_prod, Measure.prod_apply (hst.inter hR),
      lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal
        (measurable_measure_prodMk_left (hT hst))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s
    · have h1 : Prod.mk x ⁻¹' (T ⁻¹' (s ×ˢ t)) = (· * f x) ⁻¹' t := by
        ext u; simp [hTdef, hx]
      have h2 : Prod.mk x ⁻¹' (s ×ˢ t ∩ regionBetween 0 f univ) = t ∩ Ioo 0 (f x) := by
        ext y; simp [regionBetween, hx]
      simp only [Pi.mul_apply, h1, h2]
      exact ofReal_mul_volume_preimage_mul (f x) ht
    · have h1 : Prod.mk x ⁻¹' (T ⁻¹' (s ×ˢ t)) = ∅ := by ext u; simp [hTdef, hx]
      have h2 : Prod.mk x ⁻¹' (s ×ˢ t ∩ regionBetween 0 f univ) = ∅ := by ext y; simp [hx]
      simp [h1, h2]
  have heq : (μX.prod ν).map T = volume.restrict (regionBetween 0 f univ) := Measure.ext_prod hrect
  have hA : volume (regionBetween 0 f univ) = 1 := by
    have := hrect MeasurableSet.univ MeasurableSet.univ
    rwa [univ_prod_univ, measure_univ, Measure.restrict_apply_univ, eq_comm] at this
  refine ⟨hT.comp_aemeasurable hXU', ?_⟩
  rw [hlaw, heq, ProbabilityTheory.cond, hA, inv_one, one_smul]

end MeasureTheory.pdf
