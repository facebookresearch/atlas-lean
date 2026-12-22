/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A bounded incomplete metric inducing the usual topology of the real line

Use the increasing coordinate from the real line onto $(-1,1)$. A Cauchy sequence in the
pulled-back metric has a limiting coordinate in $[-1,1]$. An interior limit corresponds to
a finite real limit; either endpoint corresponds to escape in a specific direction.
-/

public section

open Set Filter Topology

namespace Real

private noncomputable abbrev chart := orderIsoIooNegOneOne ℝ

/-- **The compressed-coordinate metric on the real line.**
Pull back the ordinary distance on $(-1,1)$ through $t\mapsto t/(1+|t|)$. This metric on
$\mathbb R$ induces its ordinary topology; it is not required to induce its ordinary uniformity.

Source: Constructing this metric and identifying its topology are posed in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.19(a,b), p. 286, https://www.jirka.org/ra/. -/
@[expose, instance_reducible] noncomputable def compressedMetric : MetricSpace ℝ :=
  Topology.IsEmbedding.comapMetricSpace (orderIsoIooNegOneOne ℝ)
    (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding

/-- **Distance in the compressed real coordinate.**
For real inputs $x,y$, their compressed distance equals
$|x/(1+|x|)-y/(1+|y|)|$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.4, Exercise 7.4.19, p. 286,
https://www.jirka.org/ra/, specifies this formula. -/
theorem compressedMetric_dist (x y : ℝ) :
    compressedMetric.dist x y = |x / (1 + |x|) - y / (1 + |y|)| := by
  change |(chart x : ℝ) - (chart y : ℝ)| = _
  unfold chart orderIsoIooNegOneOne
  rfl

/-- **Cauchy sequences for the compressed real metric.**
A real sequence is Cauchy for the compressed distance exactly when it has a finite real limit
in the usual topology, tends to $+\infty$, or tends to $-\infty$. Merely escaping every bounded
set without choosing a direction does not suffice.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.4, Exercise 7.4.19(e,f), p. 286,
https://www.jirka.org/ra/, asks for a Cauchy counterexample and incompleteness. The
classification is derived here. -/
theorem cauchySeq_compressedMetric_iff (u : ℕ → ℝ) :
    @CauchySeq ℝ ℕ compressedMetric.toUniformSpace _ u ↔
      (∃ r : ℝ, Tendsto u atTop (𝓝 r)) ∨ Tendsto u atTop atTop ∨ Tendsto u atTop atBot := by
  let v (n : ℕ) := chart (u n)
  let w (n : ℕ) : ℝ := v n
  have hC : @CauchySeq ℝ ℕ compressedMetric.toUniformSpace _ u ↔ CauchySeq w := by
    rw [@Metric.cauchySeq_iff ℝ ℕ compressedMetric.toPseudoMetricSpace _ _ u,
      Metric.cauchySeq_iff (u := w)]
    rfl
  rw [hC]
  have undo (n : ℕ) : chart.symm (v n) = u n := chart.symm_apply_apply _
  constructor
  · intro hc
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    have hin : l ∈ Icc (-1 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hl
      (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (v n).property)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hin with rfl | rfl | hi
    · have hb : Tendsto v atTop atBot := (tendsto_Ioo_atBot).mpr
        (tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n ↦ (v n).property.1⟩)
      exact Or.inr (Or.inr ((chart.symm.tendsto_atBot.comp hb).congr undo))
    · have ht : Tendsto v atTop atTop := (tendsto_Ioo_atTop).mpr
        (tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n ↦ (v n).property.2⟩)
      exact Or.inr (Or.inl ((chart.symm.tendsto_atTop.comp ht).congr undo))
    · have hv : Tendsto v atTop (𝓝 (⟨l, hi⟩ : Ioo (-1 : ℝ) 1)) := tendsto_subtype_rng.mpr hl
      exact Or.inl ⟨_, ((chart.symm.continuous.tendsto _).comp hv).congr undo⟩
  · rintro (⟨r, hr⟩ | ht | hb)
    · exact ((continuous_subtype_val.comp chart.continuous).continuousAt.tendsto.comp hr).cauchySeq
    · have hv := (tendsto_Ioo_atTop).mp (chart.tendsto_atTop.comp ht)
      exact (hv.mono_right nhdsWithin_le_nhds).cauchySeq
    · have hv := (tendsto_Ioo_atBot).mp (chart.tendsto_atBot.comp hb)
      exact (hv.mono_right nhdsWithin_le_nhds).cauchySeq

/-- **The natural numbers witness incompleteness of the compressed real metric.**
The sequence $0,1,2,\ldots$ is Cauchy in the compressed metric but not in ordinary real
distance. The real line with the compressed metric is not complete.

Source: Giving such a sequence and proving incompleteness are posed as exercises in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.19(e,f), p. 286, https://www.jirka.org/ra/.
The choice of sequence is made here. -/
theorem compressedMetric_natCast_and_not_complete :
    @CauchySeq ℝ ℕ compressedMetric.toUniformSpace _ (fun n : ℕ ↦ (n : ℝ)) ∧
      ¬ CauchySeq (fun n : ℕ ↦ (n : ℝ)) ∧ ¬ @CompleteSpace ℝ compressedMetric.toUniformSpace := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc := (cauchySeq_compressedMetric_iff _).mpr (Or.inr (Or.inl ht))
  refine ⟨hc, ?_, ?_⟩
  · intro h
    obtain ⟨_, hl⟩ := cauchySeq_tendsto_of_complete h
    exact not_tendsto_atTop_of_tendsto_nhds hl ht
  · intro h
    obtain ⟨_, hl⟩ := @cauchySeq_tendsto_of_complete ℝ ℕ compressedMetric.toUniformSpace _ h _ hc
    exact not_tendsto_atTop_of_tendsto_nhds hl ht

end Real
