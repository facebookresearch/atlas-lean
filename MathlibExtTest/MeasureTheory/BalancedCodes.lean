/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.BalancedCodes
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.UniformSpace.UniformConvergence

open MeasureTheory ProbabilityTheory Set Filter Function MathlibExt.BalancedCodes
open scoped Topology ENNReal unitInterval

namespace BalancedCodesTest

private abbrev Bits := ℕ → Bool
private def off : Bits := fun _ ↦ false
private def onBits : Bits := fun _ ↦ true
private noncomputable def third : I := ⟨1 / 3, by constructor <;> norm_num⟩
private noncomputable abbrev coin := bernoulliMeasure off onBits third

private lemma off_mass : coin.real {off} = 1 / 3 := by
  have different : onBits ≠ off := fun h ↦ Bool.noConfusion (congrFun h 0)
  rw [Measure.real_def, bernoulliMeasure_apply_of_mem_of_notMem third (measurableSet_singleton _)
    (mem_singleton _) (fun h ↦ different (mem_singleton_iff.mp h)), ENNReal.coe_toReal,
    unitInterval.coe_toNNReal]; rfl

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

-- The event of an entirely false stream prescribes infinitely many bits at once. Its preimage
-- takes exactly a third of the mass and a third of each of two signed moments.
example (na : IsAtomless μ) {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∃ s, MeasurableSet s ∧ μ.real s = 1/3 ∧ (∫ x in s, f x ∂μ) = (∫ x, f x ∂μ)/3 ∧
      (∫ x in s, g x ∂μ) = (∫ x, g x ∂μ)/3 := by
  obtain ⟨T, law, moments⟩ := exists_balanced_code coin na (hf.prodMk hg)
  have m := measurableSet_singleton off
  have h := moments {off} m
  rw [integral_pair hf.restrict hg.restrict, integral_pair hf hg, off_mass, Prod.smul_mk] at h
  refine ⟨_, m.preimage law.measurable, (law.measureReal_preimage m.nullMeasurableSet).trans
    off_mass, ?_, ?_⟩
  · simpa [div_eq_inv_mul] using congrArg Prod.fst h
  · simpa [div_eq_inv_mul] using congrArg Prod.snd h

-- For an infinite product of biased coins, one choice realizes all finite patterns, even
-- on nonconsecutive coordinates, and preserves the vector mean on each pattern.
example (na : IsAtomless μ) {f : α → ℝ × ℝ} (hf : Integrable f μ) (p : ℕ → I) :
    ∃ T : α → Bits, Measurable T ∧ ∀ (s : Finset ℕ) (b : Bits),
      (∫ x in {x | ∀ i ∈ s, T x i = b i}, f x ∂μ) =
        (∏ i ∈ s, (bernoulliMeasure true false (p i)).real {b i}) • ∫ x, f x ∂μ := by
  let laws (i : ℕ) := bernoulliMeasure true false (p i)
  obtain ⟨T, law, bal⟩ := exists_balanced_code (Measure.infinitePi laws) na hf
  refine ⟨T, law.measurable, fun s b ↦ ?_⟩
  let B := (s : Set ℕ).pi (fun i ↦ {b i})
  have hm : MeasurableSet B :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ measurableSet_singleton _
  have eq := bal B hm
  have mass : (Measure.infinitePi laws).real B = ∏ i ∈ s, (laws i).real {b i} := by
    simp only [B, Measure.real_def,
      Measure.infinitePi_pi laws (fun i _ ↦ measurableSet_singleton _), ENNReal.toReal_prod]
  rw [mass] at eq; exact eq

-- Ordinary realization of a two-point law on itself is not enough: one real observable fails.
example : MeasurePreserving id coin coin ∧ ¬ (∀ f : Bits → ℝ, Integrable f coin →
    ∃ T : Bits → Bits, MeasurePreserving T coin coin ∧ ∀ C, MeasurableSet C →
      (∫ x in T ⁻¹' C, f x ∂coin) = coin.real C * ∫ x, f x ∂coin) := by
  refine ⟨MeasurePreserving.id _, fun H ↦ ?_⟩
  have na := (atomless_iff coin (measurableSet_singleton off) (by rw [off_mass]; norm_num)).mpr H
  let _ := na.nullSingletonClass
  have hz : coin.real {off} = 0 := by rw [Measure.real_def, measure_singleton]; rfl
  linarith [off_mass]

-- The nontrivial-event hypothesis in the converse cannot be dropped. A constant code into
-- a point-mass law balances every observable, even on an atomic source.
example (z : Bits) (f : α → ℝ) : MeasurePreserving (fun _ : α ↦ z) μ (Measure.dirac z) ∧
    ∀ B, MeasurableSet B → (∫ x in (fun _ : α ↦ z) ⁻¹' B, f x ∂μ) =
      (Measure.dirac z).real B * ∫ x, f x ∂μ := by
  refine ⟨⟨measurable_const, by simp [Measure.map_const]⟩, ?_⟩
  intro B _; by_cases hz : z ∈ B <;> simp [hz, Measure.real_def, Measure.dirac_apply]

-- The code must be allowed to depend on the observable. The indicator of a code's own
-- nontrivial event has integral p on that event, not p².
example {ν : Measure Bits} [IsProbabilityMeasure ν] {T : α → Bits} (law : MeasurePreserving T μ ν)
    {B : Set Bits} (m : MeasurableSet B) (hp : ν.real B ∈ Ioo (0 : ℝ) 1) :
    ∃ f : α → ℝ, Integrable f μ ∧ (∫ x in T ⁻¹' B, f x ∂μ) ≠ ν.real B * ∫ x, f x ∂μ := by
  let s := T ⁻¹' B
  have hs : MeasurableSet s := m.preimage law.measurable
  refine ⟨s.indicator (fun _ ↦ 1), (integrable_const _).indicator hs, ?_⟩
  change (∫ x in s, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) ≠ _
  have mass : μ.real s = ν.real B := law.measureReal_preimage m.nullMeasurableSet
  rw [setIntegral_indicator hs, inter_self, integral_indicator hs, setIntegral_const,
    smul_eq_mul, mul_one, mass]
  exact (mul_lt_of_lt_one_left hp.1 hp.2).ne'

private lemma decoder_limit {X Y : Type*} [MetricSpace Y] [CompleteSpace Y] {u : ℕ → X → Y}
    (hc : UniformCauchySeqOn u atTop univ) : ∃ v, TendstoUniformly u v atTop := by
  choose v hv using fun x : X ↦ cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ x))
  exact ⟨v, tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto (fun x _ ↦ hv x))⟩

-- Lebl, Basic Analysis II, v6.3, §11.2, Exercise 11.2.2, p. 151 (Prop. 11.2.3, p. 145).
-- Completeness is needed for the converse, not to pass from uniform convergence to Cauchy.
example {X Y : Type*} [MetricSpace Y] (u : ℕ → X → Y) :
    (∀ v, TendstoUniformly u v atTop → UniformCauchySeqOn u atTop univ) ∧
    (CompleteSpace Y → UniformCauchySeqOn u atTop univ → ∃ v, TendstoUniformly u v atTop) := by
  refine ⟨fun _ h ↦ (tendstoUniformlyOn_univ.mpr h).uniformCauchySeqOn, ?_⟩
  intro hc hu; let _ := hc; exact decoder_limit hu

-- Apply the uniform Cauchy criterion to measurable readouts of the bits. One code transfers
-- every such limit to the source with its law and all its real threshold moments intact.
example (ν : Measure Bits) [IsProbabilityMeasure ν] (na : IsAtomless μ) {f : α → ℝ}
    (hf : Integrable f μ) : ∃ T : α → Bits, MeasurePreserving T μ ν ∧
      ∀ u : ℕ → Bits → ℝ, (∀ n, Measurable (u n)) → UniformCauchySeqOn u atTop univ →
        ∃ v : Bits → ℝ, TendstoUniformly u v atTop ∧
          TendstoUniformly (fun n ↦ u n ∘ T) (v ∘ T) atTop ∧ μ.map (v ∘ T) = ν.map v ∧
          ∀ t : ℝ, (∫ x in {x | v (T x) < t}, f x ∂μ) = ν.real {y | v y < t} * ∫ x, f x ∂μ := by
  obtain ⟨T, law, moments⟩ := exists_balanced_code ν na hf
  refine ⟨T, law, fun u hm hc ↦ ?_⟩
  obtain ⟨v, hv⟩ := decoder_limit hc
  have mv := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hv.tendsto_at)
  exact ⟨v, hv, hv.comp T, by rw [← Measure.map_map mv law.measurable, law.map_eq],
    fun t ↦ moments _ (measurableSet_lt mv measurable_const)⟩

end BalancedCodesTest
