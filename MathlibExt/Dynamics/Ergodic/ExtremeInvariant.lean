/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Analysis/Convex/KreinMilman.lean` (Mathlib):
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Yaël Dillies

`Mathlib/Dynamics/Ergodic/Extreme.lean` (Mathlib):
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Yury Kudryashov
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Zorn
import Mathlib.Probability.ConditionalProbability

/-!
# Extreme invariant measures and the Bauer maximum principle

For a family of maps `Φ t : X → X` (`t : τ`), such as the time-`t` maps of a semiflow, the
invariant Borel probability measures form a convex set (with `ℝ≥0∞` coefficients), whose extreme
points are the ergodic measures in the sense used by J. Hofbauer and S. J. Schreiber (J. Math.
Biol. 85 (2022) 54, Section 2.2). For a single map, Mathlib proves that these are exactly the
measures that are `Ergodic` (`Ergodic.iff_mem_extremePoints`).

This file proves the facts about these extreme points that are needed to pass from an invariant
measure to an ergodic one without the ergodic decomposition:

* an extreme invariant measure gives every strictly invariant measurable set measure `0` or `1`;
* the **Bauer maximum principle**: on a topological space with `HasOuterApproxClosed` (for
  example a pseudo-metrizable space) and its Borel σ-algebra, on a nonempty set of probability
  measures that is compact for the topology of weak convergence, the integral of a bounded
  continuous function attains its maximum at an extreme point of the set (without
  `HasOuterApproxClosed` this fails: on the Sierpiński space the weak topology is indiscrete, so
  the open segment between the two Dirac masses is compact and has no extreme points);
* on a Hausdorff space with its Borel σ-algebra, the probability measures carried by a compact set
  `A` form a compact set; with `HasOuterApproxClosed` as well and every `Φ t` continuous, so do
  the invariant ones, which form an extreme subset (a face) of all invariant probability
  measures; so a bounded continuous function attains its maximum over the invariant probability
  measures carried by `A` at an extreme invariant measure carried by `A`.

## Main definitions

* `invariantProbabilityMeasures Φ`: the invariant Borel probability measures of `Φ`.
* `IsExtremeInvariant Φ μ`: `μ` is an extreme point of `invariantProbabilityMeasures Φ`.

## Main results

* `IsExtremeInvariant.measure_eq_zero_or_one`: strictly invariant sets have measure `0` or `1`.
* `exists_mem_extremePoints_forall_integral_le`: the Bauer maximum principle, on a space with
  `HasOuterApproxClosed` and its Borel σ-algebra.
* `isCompact_setOf_measure_eq_one`, `isCompact_setOf_invariant_measure_eq_one`: on a Hausdorff
  space with its Borel σ-algebra (and `HasOuterApproxClosed` and continuous `Φ t` for the second),
  compactness of the (invariant) probability measures carried by a compact set.
* `exists_isExtremeInvariant_forall_integral_le`: under the hypotheses of the second, some extreme
  invariant measure carried by a compact set `A` maximizes a bounded continuous integral over the
  invariant probability measures carried by `A`, if one of them exists.

## References

* H. Bauer, *Minimalstellen von Funktionen und Extremalpunkte*, Arch. Math. 9 (1958), 389–393.
* J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85 (2022) 54,
  Section 2.2 (invariant and ergodic measures) and Appendix A (proof of Lemma 2).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathlibExt.Dynamics.Ergodic

variable {X τ : Type*} [MeasurableSpace X]

section Segment

/- The integral against a point of the open segment `(ν₁, ν₂)` of measures (with `ℝ≥0∞`
coefficients) is the corresponding convex combination of the two integrals. -/
private theorem integral_eq_of_mem_openSegment {μ ν₁ ν₂ : Measure X}
    (h : μ ∈ openSegment ℝ≥0∞ ν₁ ν₂) {g : X → ℝ} (hg₁ : Integrable g ν₁)
    (hg₂ : Integrable g ν₂) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      ∫ x, g x ∂μ = a * ∫ x, g x ∂ν₁ + b * ∫ x, g x ∂ν₂ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have ha' : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha', ENNReal.toReal_pos hb.ne' hb', ?_,
    ?_⟩
  · rw [← ENNReal.toReal_add ha' hb', hab, ENNReal.toReal_one]
  · rw [integral_add_measure (hg₁.smul_measure ha') (hg₂.smul_measure hb'),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

/- The measures of `t` that maximize `∫ g` over `t` form an extreme subset of `t`. -/
private theorem isExtreme_setOf_forall_integral_le {t : Set (Measure X)} {g : X → ℝ}
    (hg : ∀ ν ∈ t, Integrable g ν) :
    IsExtreme ℝ≥0∞ t {μ ∈ t | ∀ ν ∈ t, ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ} := by
  refine ⟨sep_subset _ _, ?_⟩
  rintro ν₁ hν₁ ν₂ hν₂ μ ⟨-, hmax⟩ hseg
  refine ⟨hν₁, fun ν hν => (hmax ν hν).trans ?_⟩
  obtain ⟨a, b, ha, hb, hab, hint⟩ :=
    integral_eq_of_mem_openSegment hseg (hg _ hν₁) (hg _ hν₂)
  have h2 := hmax ν₂ hν₂
  by_contra hlt
  push Not at hlt
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_pos ha (sub_pos.2 hlt), mul_nonneg hb.le (sub_nonneg.2 h2)]

end Segment

section Bauer

variable [TopologicalSpace X] [HasOuterApproxClosed X] [BorelSpace X]

/-- **Bauer maximum principle for probability measures.** Let `X` be a topological space with
`HasOuterApproxClosed` (for example a pseudo-metrizable space) and its Borel σ-algebra, and let `s`
be a nonempty set of probability measures on `X` that is compact for the topology of weak
convergence (as a subset of `ProbabilityMeasure X`). Then for every bounded continuous
`h : X → ℝ` there is an extreme point `μ` of `s` (for convex combinations with `ℝ≥0∞`
coefficients) with `∫ h dν ≤ ∫ h dμ` for all `ν ∈ s`.

The proof is that of the Krein–Milman lemma (`IsCompact.extremePoints_nonempty`), run inside the
set of maximizers, with the separation of two distinct probability measures by a bounded
continuous function in place of the Hahn–Banach theorem.

Source: derived here, after H. Bauer, *Minimalstellen von Funktionen und Extremalpunkte*, Arch.
Math. 9 (1958), 389–393, whose principle concerns compact convex sets of locally convex spaces. -/
theorem exists_mem_extremePoints_forall_integral_le {s : Set (Measure X)}
    (hprob : ∀ ν ∈ s, IsProbabilityMeasure ν)
    (hcomp : IsCompact {ν : ProbabilityMeasure X | (ν : Measure X) ∈ s}) (hne : s.Nonempty)
    (h : X →ᵇ ℝ) :
    ∃ μ ∈ s.extremePoints ℝ≥0∞, ∀ ν ∈ s, ∫ x, h x ∂ν ≤ ∫ x, h x ∂μ := by
  classical
  set P : Set (Measure X) → Set (ProbabilityMeasure X) :=
    fun t => {ν : ProbabilityMeasure X | (ν : Measure X) ∈ t} with hP
  have hint : ∀ g : X →ᵇ ℝ, ∀ ν ∈ s, Integrable (fun x => g x) ν := fun g ν hν => by
    have := hprob ν hν
    exact g.integrable ν
  have hcont : ∀ g : X →ᵇ ℝ, Continuous fun ν : ProbabilityMeasure X => ∫ x, g x ∂(ν : Measure X) :=
    fun g => ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  -- the lift of a subset of `s` to `ProbabilityMeasure X` is nonempty iff the subset is
  have hlift : ∀ ν ∈ s, ∃ ν' : ProbabilityMeasure X, (ν' : Measure X) = ν := fun ν hν =>
    ⟨⟨ν, hprob ν hν⟩, rfl⟩
  have hPne : ∀ t ⊆ s, t.Nonempty → (P t).Nonempty := by
    rintro t hts ⟨ν, hν⟩
    obtain ⟨ν', rfl⟩ := hlift ν (hts hν)
    exact ⟨ν', hν⟩
  have hPmono : ∀ t ⊆ s, P t ⊆ P s := fun t hts ν hν => hts hν
  -- maximizers of `∫ g` over a subset of `s` whose lift is closed and nonempty
  have hmax : ∀ g : X →ᵇ ℝ, ∀ t ⊆ s, t.Nonempty → IsClosed (P t) →
      ({μ ∈ t | ∀ ν ∈ t, ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ}).Nonempty ∧
      IsClosed (P {μ ∈ t | ∀ ν ∈ t, ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ}) := by
    intro g t hts htne htcl
    have htc : IsCompact (P t) := hcomp.of_isClosed_subset htcl (hPmono t hts)
    refine ⟨?_, ?_⟩
    · obtain ⟨ν₀, hν₀, hν₀max⟩ :=
        htc.exists_isMaxOn (hPne t hts htne) (hcont g).continuousOn
      refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
      obtain ⟨ν', rfl⟩ := hlift ν (hts hν)
      exact hν₀max hν
    · have : P {μ ∈ t | ∀ ν ∈ t, ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ} =
          P t ∩ ⋂ ν ∈ t, (fun ν' : ProbabilityMeasure X => ∫ x, g x ∂(ν' : Measure X)) ⁻¹'
            Ici (∫ x, g x ∂ν) := by
        ext ν'
        simp [hP]
      rw [this]
      exact htcl.inter (isClosed_biInter fun ν _ => isClosed_Ici.preimage (hcont g))
  set M := {μ ∈ s | ∀ ν ∈ s, ∫ x, h x ∂ν ≤ ∫ x, h x ∂μ} with hM
  have hsCl : IsClosed (P s) := hcomp.isClosed
  obtain ⟨hMne, hMcl⟩ := hmax h s subset_rfl hne hsCl
  set F : Set (Set (Measure X)) :=
    {t | t.Nonempty ∧ IsClosed (P t) ∧ IsExtreme ℝ≥0∞ s t ∧ t ⊆ M} with hF
  have hMF : M ∈ F := ⟨hMne, hMcl, isExtreme_setOf_forall_integral_le (hint h), subset_rfl⟩
  obtain ⟨m, hmin⟩ : ∃ m, Minimal (· ∈ F) m := by
    refine zorn_superset F fun c hcF hchain => ?_
    obtain rfl | hcne := c.eq_empty_or_nonempty
    · exact ⟨M, hMF, fun _ h => h.elim⟩
    refine ⟨⋂₀ c, ⟨?_, ?_, isExtreme_sInter hcne fun t ht => (hcF ht).2.2.1, ?_⟩,
      fun t ht => sInter_subset_of_mem ht⟩
    · have hPc : P (⋂₀ c) = ⋂ t : c, P t := by
        ext ν
        simp [hP]
      have : Nonempty c := hcne.to_subtype
      have hne' : (⋂ t : c, P t).Nonempty := by
        refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
          (fun t u => ?_) (fun t => hPne t ((hcF t.2).2.2.2.trans (sep_subset _ _))
            (hcF t.2).1)
          (fun t => hcomp.of_isClosed_subset (hcF t.2).2.1
            (hPmono t ((hcF t.2).2.2.2.trans (sep_subset _ _))))
          fun t => (hcF t.2).2.1
        obtain htu | hut := hchain.total t.2 u.2
        · exact ⟨t, subset_rfl, fun ν hν => htu hν⟩
        · exact ⟨u, fun ν hν => hut hν, subset_rfl⟩
      obtain ⟨ν, hν⟩ := hne'
      rw [← hPc] at hν
      exact ⟨ν, hν⟩
    · have hPc : P (⋂₀ c) = ⋂ t ∈ c, P t := by
        ext ν
        simp [hP]
      rw [hPc]
      exact isClosed_biInter fun t ht => (hcF ht).2.1
    · obtain ⟨t, ht⟩ := hcne
      exact (sInter_subset_of_mem ht).trans (hcF ht).2.2.2
  obtain ⟨hmne, hmcl, hmext, hmM⟩ := hmin.prop
  obtain ⟨x, hx⟩ := hmne
  have hms : m ⊆ s := hmM.trans (sep_subset _ _)
  have hxm : m = {x} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩
    by_contra hyx
    have := hprob x (hms hx)
    have := hprob y (hms hy)
    obtain ⟨g, hg⟩ : ∃ g : X →ᵇ ℝ, ∫ z, g z ∂y ≠ ∫ z, g z ∂x := by
      by_contra hall
      push Not at hall
      exact hyx (ext_of_forall_integral_eq_of_IsFiniteMeasure hall)
    obtain ⟨hm'ne, hm'cl⟩ := hmax g m hms ⟨x, hx⟩ hmcl
    have hm'F : {μ ∈ m | ∀ ν ∈ m, ∫ z, g z ∂ν ≤ ∫ z, g z ∂μ} ∈ F :=
      ⟨hm'ne, hm'cl,
        hmext.trans (isExtreme_setOf_forall_integral_le fun ν hν => hint g ν (hms hν)),
        (sep_subset _ _).trans hmM⟩
    have heq := hmin.eq_of_ge hm'F (sep_subset _ _)
    have hx' : x ∈ {μ ∈ m | ∀ ν ∈ m, ∫ z, g z ∂ν ≤ ∫ z, g z ∂μ} := heq ▸ hx
    have hy' : y ∈ {μ ∈ m | ∀ ν ∈ m, ∫ z, g z ∂ν ≤ ∫ z, g z ∂μ} := heq ▸ hy
    exact hg (le_antisymm (hx'.2 y hy) (hy'.2 x hx))
  refine ⟨x, ?_, (hmM hx).2⟩
  rw [hxm] at hmext
  exact hmext.mem_extremePoints

end Bauer

section Invariant

/-- **Invariant probability measures of a family of maps.** The probability measures `ν` on `X`
such that, for every `t : τ`, the map `Φ t : X → X` is measurable and `Φ t _* ν = ν`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (invariant
Borel probability measures of a semiflow). -/
def invariantProbabilityMeasures (Φ : τ → X → X) : Set (Measure X) :=
  {ν | (∀ t, MeasurePreserving (Φ t) ν ν) ∧ IsProbabilityMeasure ν}

/-- **Extreme invariant measures of a family of maps.** `μ` is an extreme point of the
invariant Borel probability measures of `Φ` for convex combinations with `ℝ≥0∞` coefficients:
`μ` is invariant, and whenever `μ = a ν₁ + b ν₂` with `ν₁, ν₂` invariant probability measures,
`a, b > 0` and `a + b = 1`, then `ν₁ = μ`. This is the definition of an ergodic measure used by
Hofbauer and Schreiber.

Source: J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85
(2022) 54, Section 2.2 (definition of an ergodic measure). -/
def IsExtremeInvariant (Φ : τ → X → X) (μ : Measure X) : Prop :=
  μ ∈ (invariantProbabilityMeasures Φ).extremePoints ℝ≥0∞

theorem IsExtremeInvariant.mem {Φ : τ → X → X} {μ : Measure X} (hμ : IsExtremeInvariant Φ μ) :
    μ ∈ invariantProbabilityMeasures Φ :=
  hμ.1

theorem IsExtremeInvariant.isProbabilityMeasure {Φ : τ → X → X} {μ : Measure X}
    (hμ : IsExtremeInvariant Φ μ) : IsProbabilityMeasure μ :=
  hμ.1.2

theorem IsExtremeInvariant.measurePreserving {Φ : τ → X → X} {μ : Measure X}
    (hμ : IsExtremeInvariant Φ μ) (t : τ) : MeasurePreserving (Φ t) μ μ :=
  hμ.1.1 t

/-- **Strictly invariant sets have measure `0` or `1`.** If `μ` is an extreme invariant
probability measure of `Φ` and `s` is a measurable set with `Φ t ⁻¹' s = s` for every `t`, then
`μ s = 0` or `μ s = 1`.

Source: derived here; the proof is that of Mathlib's
`Ergodic.of_mem_extremePoints_measure_univ_eq` for a single map, run for a family of maps. -/
theorem IsExtremeInvariant.measure_eq_zero_or_one {Φ : τ → X → X} {μ : Measure X}
    (hμ : IsExtremeInvariant Φ μ) {s : Set X} (hs : MeasurableSet s)
    (hinv : ∀ t, Φ t ⁻¹' s = s) : μ s = 0 ∨ μ s = 1 := by
  have := hμ.isProbabilityMeasure
  by_contra H
  push Not at H
  obtain ⟨h0, h1⟩ := H
  have h0' : μ sᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub hs]
    intro h
    exact h1 (le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h))
  have hmem : ∀ {u : Set X}, MeasurableSet u → (∀ t, Φ t ⁻¹' u = u) → μ u ≠ 0 →
      ProbabilityTheory.cond μ u ∈ invariantProbabilityMeasures Φ := by
    intro u hu hinvu hμu
    refine ⟨fun t => ?_, ProbabilityTheory.cond_isProbabilityMeasure hμu⟩
    have := (hμ.measurePreserving t).restrict_preimage hu
    rw [hinvu t] at this
    exact this.smul_measure _
  have hinvc : ∀ t, Φ t ⁻¹' sᶜ = sᶜ := fun t => by rw [preimage_compl, hinv t]
  have hcond : ProbabilityTheory.cond μ s = μ := by
    refine hμ.2 (hmem hs hinv h0) (hmem hs.compl hinvc h0') ⟨μ s, μ sᶜ, pos_iff_ne_zero.2 h0,
      pos_iff_ne_zero.2 h0', by rw [measure_add_measure_compl hs, measure_univ], ?_⟩
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, smul_smul, smul_smul,
      ENNReal.mul_inv_cancel h0 (measure_ne_top _ _),
      ENNReal.mul_inv_cancel h0' (measure_ne_top _ _), one_smul, one_smul,
      Measure.restrict_add_restrict_compl hs]
  have : ProbabilityTheory.cond μ s sᶜ = 0 := by
    rw [ProbabilityTheory.cond_apply hs, inter_compl_self, measure_empty, mul_zero]
  rw [hcond] at this
  exact h0' this

/- The Dirac mass at a common fixed point of measurable maps is an extreme invariant measure. -/
theorem isExtremeInvariant_dirac [MeasurableSingletonClass X] {Φ : τ → X → X}
    (hΦ : ∀ t, Measurable (Φ t)) {p : X} (hp : ∀ t, Φ t p = p) :
    IsExtremeInvariant Φ (Measure.dirac p) := by
  refine ⟨⟨fun t => ⟨hΦ t, by rw [Measure.map_dirac' (hΦ t), hp t]⟩, inferInstance⟩, ?_⟩
  rintro ν₁ ⟨-, hν₁⟩ ν₂ ⟨-, -⟩ ⟨a, b, ha, -, -, hsum⟩
  have hle : a • ν₁ ≤ Measure.dirac p := hsum ▸ Measure.le_add_right le_rfl
  have h0 : ν₁ {p}ᶜ = 0 := by
    have h := Measure.le_iff'.1 hle {p}ᶜ
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' p (measurableSet_singleton p).compl,
      indicator_of_notMem (by simp), nonpos_iff_eq_zero, mul_eq_zero] at h
    exact h.resolve_left ha.ne'
  ext s hs
  rw [Measure.dirac_apply' p hs]
  by_cases hps : p ∈ s
  · rw [indicator_of_mem hps, Pi.one_apply]
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = ν₁ {p} := ((prob_compl_eq_zero_iff (measurableSet_singleton p)).1 h0).symm
      _ ≤ ν₁ s := measure_mono (singleton_subset_iff.2 hps)
  · rw [indicator_of_notMem hps]
    refine measure_mono_null (show s ⊆ {p}ᶜ from fun x hx hxp => hps ?_) h0
    rw [mem_singleton_iff] at hxp
    exact hxp ▸ hx

/- The invariant probability measures carried by a set `A` form an extreme subset (a face) of
the invariant probability measures. -/
theorem isExtreme_setOf_measure_eq_one (Φ : τ → X → X) (A : Set X) :
    IsExtreme ℝ≥0∞ (invariantProbabilityMeasures Φ)
      {ν ∈ invariantProbabilityMeasures Φ | ν A = 1} := by
  refine ⟨sep_subset _ _, ?_⟩
  rintro x hx y hy z ⟨-, hzA⟩ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hx, ?_⟩
  have := hx.2
  have := hy.2
  have ha' : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have hzA' : a.toReal * (x A).toReal + b.toReal * (y A).toReal = 1 := by
    have := congrArg ENNReal.toReal hzA
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ha' (measure_ne_top _ _))
        (ENNReal.mul_ne_top hb' (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_one] at this
    exact this
  have hab' : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha' hb', hab, ENNReal.toReal_one]
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha'
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb'
  have hx1 : (x A).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := x) (s := A))
  have hy1 : (y A).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := y) (s := A))
  have hxA : (x A).toReal = 1 := by nlinarith
  exact (ENNReal.toReal_eq_one_iff _).1 hxA

variable [TopologicalSpace X] [T2Space X] [HasOuterApproxClosed X] [BorelSpace X]

omit [HasOuterApproxClosed X] in
/-- **Probability measures carried by a compact set.** Let `X` be a Hausdorff space with its Borel
σ-algebra. If `A ⊆ X` is compact, the probability measures `ν` on `X` with `ν A = 1` form a
compact subset of `ProbabilityMeasure X` (topology of weak convergence).

Source: derived here from Prokhorov's theorem in Mathlib
(`isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le`). -/
theorem isCompact_setOf_measure_eq_one {A : Set X} (hA : IsCompact A) :
    IsCompact {ν : ProbabilityMeasure X | (ν : Measure X) A = 1} := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (E := X)
    (u := fun _ => 0) (K := fun _ => A) tendsto_const_nhds (fun _ => hA) (Or.inr monotone_const)
  convert h using 1
  ext ν
  simp only [mem_ofPred_eq, nonpos_iff_eq_zero, forall_const]
  rw [ProbabilityMeasure.null_iff_toMeasure_null, prob_compl_eq_zero_iff hA.measurableSet]

/-- **Compactness of invariant measures carried by a compact set.** Let `X` be a Hausdorff space
with `HasOuterApproxClosed` (for example a metrizable space) and its Borel σ-algebra. If every
`Φ t : X → X` is continuous and `A ⊆ X` is compact, then the invariant probability measures `ν`
of `Φ` with `ν A = 1` form a compact subset of `ProbabilityMeasure X` (topology of weak
convergence).

Source: derived here from `isCompact_setOf_measure_eq_one`. -/
theorem isCompact_setOf_invariant_measure_eq_one {Φ : τ → X → X} (hΦ : ∀ t, Continuous (Φ t))
    {A : Set X} (hA : IsCompact A) :
    IsCompact {ν : ProbabilityMeasure X |
      (ν : Measure X) ∈ invariantProbabilityMeasures Φ ∧ (ν : Measure X) A = 1} := by
  set T : Set (ProbabilityMeasure X) := {ν | (ν : Measure X) A = 1} with hT
  have hTc : IsCompact T := isCompact_setOf_measure_eq_one hA
  have hinvcl : IsClosed {ν : ProbabilityMeasure X |
      ∀ t, MeasurePreserving (Φ t) (ν : Measure X) (ν : Measure X)} := by
    have : {ν : ProbabilityMeasure X |
        ∀ t, MeasurePreserving (Φ t) (ν : Measure X) (ν : Measure X)} =
        ⋂ t, {ν | ProbabilityMeasure.map ν (Φ t) = ν} := by
      ext ν
      simp only [mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun t => ?_
      rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map]
      exact ⟨fun h => h.map_eq, fun h => ⟨(hΦ t).measurable, h⟩⟩
    rw [this]
    exact isClosed_iInter fun t => isClosed_eq (ProbabilityMeasure.continuous_map (hΦ t))
      continuous_id
  have : {ν : ProbabilityMeasure X |
      (ν : Measure X) ∈ invariantProbabilityMeasures Φ ∧ (ν : Measure X) A = 1} =
      {ν : ProbabilityMeasure X | ∀ t, MeasurePreserving (Φ t) (ν : Measure X) (ν : Measure X)}
        ∩ T := by
    ext ν
    refine ⟨fun ⟨⟨hpres, _⟩, hA1⟩ => ⟨hpres, hA1⟩,
      fun ⟨hpres, hA1⟩ => ⟨⟨hpres, inferInstance⟩, hA1⟩⟩
  rw [this]
  exact hTc.inter_left hinvcl

/-- **Extreme invariant maximizers.** Let `X` be a Hausdorff space with `HasOuterApproxClosed`
(for example a metrizable space) and its Borel σ-algebra, let every `Φ t : X → X` be continuous,
let `A ⊆ X` be compact, and assume that some invariant probability measure `η` of `Φ` has
`η A = 1`. Then for every bounded continuous `h : X → ℝ` there is an extreme invariant measure `μ`
of `Φ` with `μ A = 1` and `∫ h dν ≤ ∫ h dμ` for every invariant probability measure `ν` of `Φ`
with `ν A = 1`.

Source: derived here from the Bauer maximum principle
(`exists_mem_extremePoints_forall_integral_le`); this replaces the ergodic decomposition in the
proof of J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Appendix A, Lemma 2. -/
theorem exists_isExtremeInvariant_forall_integral_le {Φ : τ → X → X}
    (hΦ : ∀ t, Continuous (Φ t)) {A : Set X} (hA : IsCompact A) {η : Measure X}
    (hη : η ∈ invariantProbabilityMeasures Φ) (hηA : η A = 1) (h : X →ᵇ ℝ) :
    ∃ μ, IsExtremeInvariant Φ μ ∧ μ A = 1 ∧
      ∀ ν ∈ invariantProbabilityMeasures Φ, ν A = 1 → ∫ x, h x ∂ν ≤ ∫ x, h x ∂μ := by
  obtain ⟨μ, hμ, hmax⟩ := exists_mem_extremePoints_forall_integral_le
    (s := {ν ∈ invariantProbabilityMeasures Φ | ν A = 1}) (fun ν hν => hν.1.2)
    (isCompact_setOf_invariant_measure_eq_one hΦ hA) ⟨η, hη, hηA⟩ h
  exact ⟨μ, (isExtreme_setOf_measure_eq_one Φ A).extremePoints_subset_extremePoints hμ,
    (extremePoints_subset hμ).2, fun ν hν hνA => hmax ν ⟨hν, hνA⟩⟩

end Invariant

end MathlibExt.Dynamics.Ergodic
