/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import MathlibExt.InformationTheory.DonskerVaradhanFormula
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Relative entropy as a supremum over finite partitions

Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
§4.2, Theorem 4.5 (Gelfand–Yaglom–Perez), equation (4.9).
-/

public section

namespace InformationTheory

open Filter MeasureTheory Real Topology
open scoped ENNReal
open MathlibExt.InformationTheory.DonskerVaradhan

/-- A sequence of simple tests approximates the Donsker–Varadhan value of a bounded measurable
real test. The same sequence works for both integrals, even when the measures are singular. -/
private theorem exists_simpleFunc_tendsto_ofReal_integral_sub_log_integral_exp
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NeZero ν] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∃ s : ℕ → SimpleFunc α ℝ,
      Tendsto (fun n ↦ ENNReal.ofReal (∫ x, s n x ∂μ - log (∫ x, exp (s n x) ∂ν))) atTop
        (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ - log (∫ x, exp (f x) ∂ν)))) := by
  let K := max 0 C
  let s := hf.stronglyMeasurable.approxBounded K
  have hs (n x) : ‖s n x‖ ≤ K := hf.stronglyMeasurable.norm_approxBounded_le (le_max_left _ _) n x
  have hlim (x) : Tendsto (fun n ↦ s n x) atTop (𝓝 (f x)) :=
    hf.stronglyMeasurable.tendsto_approxBounded_of_norm_le (by
      simpa only [Real.norm_eq_abs] using (hC x).trans (le_max_right 0 C))
  have hμ : Tendsto (fun n ↦ ∫ x, s n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ (s n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ (hs n)) (ae_of_all _ hlim)
  have hν : Tendsto (fun n ↦ ∫ x, exp (s n x) ∂ν) atTop (𝓝 (∫ x, exp (f x) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ exp K)
      (fun n ↦ (s n).measurable.exp.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ (Real.continuous_exp.tendsto _).comp (hlim x))
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hs n x))
  have hpos := integral_exp_pos (integrable_of_bounded (μ := ν) hf hC).2
  exact ⟨s, (ENNReal.continuous_ofReal.tendsto _).comp
    (hμ.sub ((Real.continuousAt_log hpos.ne').tendsto.comp hν))⟩

private theorem simpleTest_le_partitionSup {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : SimpleFunc α ℝ) :
    ENNReal.ofReal (∫ x, s x ∂μ - log (∫ x, exp (s x) ∂ν)) ≤
      ⨆ (n : ℕ) (part : α → Fin n) (_ : Measurable part), klDiv (μ.map part) (ν.map part) := by
  classical
  let n := Fintype.card s.range
  let e := Fintype.equivFin ↥s.range
  let part (x : α) : Fin n := e ⟨s x, s.mem_range_self x⟩
  let g (i : Fin n) : ℝ := (e.symm i).val
  have hpart : Measurable part := (Measurable.of_discrete (f := e)).comp
    s.measurable.subtype_mk
  have hg : Measurable g := Measurable.of_discrete
  have hgpart (x) : g (part x) = s x := by simp [g, part]
  have bound (i : Fin n) : |g i| ≤ ∑ j, |g j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) (Finset.mem_univ i)
  have h := ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := μ.map part) (ν := ν.map part) hg bound
  rw [integral_map hpart.aemeasurable hg.aestronglyMeasurable,
    integral_map hpart.aemeasurable hg.exp.aestronglyMeasurable] at h
  simp only [hgpart] at h
  exact h.trans (le_iSup_of_le n (le_iSup_of_le part (le_iSup_of_le hpart le_rfl)))

private theorem klDiv_partitionSup {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ (n : ℕ) (part : α → Fin n) (_ : Measurable part),
      klDiv (μ.map part) (ν.map part) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ iSup_le fun part ↦ iSup_le fun h ↦ klDiv_map_le _ _ h)
  rw [MathlibExt.InformationTheory.DonskerVaradhan.klDiv_eq_iSup]
  apply iSup_le
  intro f
  apply iSup_le
  rintro ⟨hf, C, hC⟩
  obtain ⟨s, hlim⟩ := exists_simpleFunc_tendsto_ofReal_integral_sub_log_integral_exp μ ν hf hC
  exact le_of_tendsto' hlim fun n ↦ simpleTest_le_partitionSup μ ν (s n)


/-- Relative entropy in nats of the labels of a finite measurable partition. A cell of
positive `μ`-mass and zero `ν`-mass gives infinite divergence; otherwise the value is the
finite log-ratio sum over cells. In particular this applies to labels `β = Fin n`. -/
private theorem klDiv_map_eq_partition_sum {α β : Type*} [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (label : α → β) (hlabel : Measurable label) :
    klDiv (μ.map label) (ν.map label) =
      if ∃ i, ν (label ⁻¹' {i}) = 0 ∧ μ (label ⁻¹' {i}) ≠ 0 then ∞ else
        ENNReal.ofReal (∑ i, μ.real (label ⁻¹' {i}) * Real.log
          (μ.real (label ⁻¹' {i}) / ν.real (label ⁻¹' {i}))) := by
  classical
  let p := (μ.map label).toPMF
  let q := (ν.map label).toPMF
  have hp (i) : p i = μ (label ⁻¹' {i}) := Measure.map_apply hlabel (measurableSet_singleton i)
  have hq (i) : q i = ν (label ⁻¹' {i}) := Measure.map_apply hlabel (measurableSet_singleton i)
  split_ifs with h
  · have htop := (klDiv_toMeasure_eq_top_iff (p := p) (q := q)).mpr (by simpa only [hp, hq] using h)
    simpa only [p, q, Measure.toPMF_toMeasure] using htop
  · have hs (i) (hi : q i = 0) : p i = 0 := by
      by_contra hn
      exact h ⟨i, (hq i).symm.trans hi, fun hz ↦ hn ((hp i).trans hz)⟩
    simpa only [p, q, Measure.toPMF_toMeasure, Measure.toPMF_apply,
      Measure.map_apply hlabel (measurableSet_singleton _), measureReal_def] using
      klDiv_toMeasure_eq_ofReal_sum hs

/-- Cell formula specialized to `Fin n` labels, with the usual decidability instance on `Fin n`. -/
private theorem klDiv_map_fin_eq_partition_sum {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (label : α → Fin n) (hlabel : Measurable label) :
    klDiv (μ.map label) (ν.map label) =
      if ∃ i, ν (label ⁻¹' {i}) = 0 ∧ μ (label ⁻¹' {i}) ≠ 0 then ∞ else
        ENNReal.ofReal (∑ i, μ.real (label ⁻¹' {i}) * Real.log
          (μ.real (label ⁻¹' {i}) / ν.real (label ⁻¹' {i}))) := by
  have h := klDiv_map_eq_partition_sum μ ν label hlabel
  split_ifs with hbad
  · simpa only [ite_eq_left hbad] using h
  · simpa only [ite_eq_right hbad] using h


/-- **Gelfand–Yaglom–Perez partition formula.** For probability laws $P,Q$ on a measurable
space, $D(P\Vert Q)$ in nats is the supremum, over finite measurable partitions $(E_i)$,
of $\sum_i P(E_i)\log(P(E_i)/Q(E_i))$. A cell with positive $P$-mass and zero $Q$-mass gives
infinite divergence, and a zero-$P$ cell contributes zero. Empty cells may be included.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §4.2, Theorem 4.5, (4.9). -/
theorem klDiv_eq_iSup_partition_sum {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ (n : ℕ) (label : α → Fin n) (_ : Measurable label),
      if ∃ i, Q (label ⁻¹' {i}) = 0 ∧ P (label ⁻¹' {i}) ≠ 0 then ∞ else
        ENNReal.ofReal (∑ i, P.real (label ⁻¹' {i}) * log
          (P.real (label ⁻¹' {i}) / Q.real (label ⁻¹' {i}))) := by
  rw [klDiv_partitionSup]
  apply iSup_congr; intro n
  apply iSup_congr; intro label
  apply iSup_congr; intro h
  exact klDiv_map_fin_eq_partition_sum P Q label h


end InformationTheory
