/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PerfectCompetitionWithAdverseSelection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Tests for perfect competition with adverse selection

Economies with one type and one contract, both `()`. In the `n`-th perturbation the only contract
is available and its behavioral type has mass `1 / (n + 1)`.

* With no consumers, `μ = 0`, the zero price vector and the zero allocation are an equilibrium of
  `equilibriumSet`, for any utility and cost: the behavioral type buys the contract at price zero,
  its own cost. The wanted specification `equilibrium` cannot take this economy, which has no
  consumers.
* With a unit mass of consumers, utility `-p` and cost zero, which satisfy the assumptions of
  `equilibrium`, the zero price vector and the allocation in which every consumer buys the contract
  are an equilibrium of `equilibrium`.
* Under the assumptions of `equilibrium`, its set of equilibria is `equilibriumSet`.
-/

open Filter MeasureTheory TopologicalSpace
open scoped Topology NNReal ENNReal

namespace DomainsTest.Economics.PerfectCompetitionWithAdverseSelection

open WantedExt.Economics.PerfectCompetitionWithAdverseSelection

-- The mass of the behavioral type in the `n`-th perturbation.
private noncomputable def behavioralMass (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private theorem behavioralMass_pos (n : ℕ) : 0 < behavioralMass n := by
  unfold behavioralMass
  positivity

private theorem tendsto_behavioralMass : Tendsto behavioralMass atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simpa [behavioralMass] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

-- The unit point mass, as a finite measure.
private noncomputable def unitMass (Ω : Type*) [MeasurableSpace Ω] (a : Ω) : FiniteMeasure Ω :=
  ⟨Measure.dirac a, inferInstance⟩

private theorem toMeasure_unitMass (Ω : Type*) [MeasurableSpace Ω] (a : Ω) :
    ((unitMass Ω a : FiniteMeasure Ω) : Measure Ω) = Measure.dirac a :=
  rfl

-- The behavioral type of the one contract, with mass `behavioralMass n`.
private noncomputable def behavioral (n : ℕ) : FiniteMeasure Unit :=
  behavioralMass n • unitMass Unit ()

private theorem toMeasure_behavioral (n : ℕ) :
    ((behavioral n : FiniteMeasure Unit) : Measure Unit) =
      (behavioralMass n : ℝ≥0∞) • Measure.dirac () := by
  rw [behavioral, FiniteMeasure.toMeasure_smul, toMeasure_unitMass, ENNReal.smul_def]

-- In the `n`-th perturbation the one contract is available and its behavioral type has mass
-- `behavioralMass n`.
private theorem isPerturbation_behavioral (n : ℕ) :
    IsPerturbation Unit Finset.univ (behavioral n) := by
  refine ⟨ae_of_all _ fun x => Finset.mem_univ x, fun x _ => ?_⟩
  rw [toMeasure_behavioral, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton_iff.2
    (Subsingleton.elim () x)), smul_eq_mul, mul_one]
  exact ENNReal.coe_pos.2 (behavioralMass_pos n)

private theorem perturbationsConverge_behavioral :
    PerturbationsConverge Unit (fun _ => Finset.univ) behavioral := by
  refine ⟨fun x => ⟨fun _ => x, fun _ => Finset.mem_univ x, tendsto_const_nhds⟩, ?_⟩
  have h : ∀ n, (behavioral n).mass = behavioralMass n := by
    intro n
    rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, toMeasure_behavioral, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ ()), smul_eq_mul, mul_one]
  simp_rw [h]
  exact NNReal.tendsto_coe.2 tendsto_behavioralMass

-- With one contract, every type's utility from it is the supremum of its available utilities.
private theorem utility_eq_iSup (V : Unit → ℝ → Unit ⊕ Unit → EReal) (q : Unit → ℝ)
    (z : (Unit ⊕ Unit) × Unit) :
    V z.2 (q z.2) z.1 = ⨆ x : ((Finset.univ : Finset Unit) : Set Unit), V x (q x) z.1 :=
  le_antisymm (le_iSup_of_le ⟨z.2, by simp⟩ le_rfl) (iSup_le fun _ => le_rfl)

-- The allocation of the behavioral type in the `n`-th perturbation.
private noncomputable def behavioralAllocation (n : ℕ) : FiniteMeasure ((Unit ⊕ Unit) × Unit) :=
  behavioralMass n • unitMass _ (Sum.inr (), ())

private theorem toMeasure_behavioralAllocation (n : ℕ) :
    ((behavioralAllocation n : FiniteMeasure _) : Measure ((Unit ⊕ Unit) × Unit)) =
      (behavioralMass n : ℝ≥0∞) • Measure.dirac (Sum.inr (), ()) := by
  rw [behavioralAllocation, FiniteMeasure.toMeasure_smul, toMeasure_unitMass, ENNReal.smul_def]

private theorem map_fst_behavioralAllocation (n : ℕ) :
    ((behavioralAllocation n : FiniteMeasure _) : Measure ((Unit ⊕ Unit) × Unit)).map Prod.fst =
      ((behavioral n).map Sum.inr : FiniteMeasure (Unit ⊕ Unit)) := by
  rw [toMeasure_behavioralAllocation, FiniteMeasure.toMeasure_map, toMeasure_behavioral,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_inr.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_inr]

-- The behavioral allocations tend to zero.
private theorem tendsto_behavioralAllocation :
    Tendsto behavioralAllocation atTop (𝓝 0) := by
  have h := tendsto_behavioralMass.smul_const (unitMass ((Unit ⊕ Unit) × Unit) (Sum.inr (), ()))
  rwa [zero_smul] at h

/-- With no consumers, the zero price vector and the zero allocation are an equilibrium, for any
utility and cost. -/
theorem zero_mem_equilibriumSet (U : Unit → ℝ → Unit → ℝ) (c : Unit → Unit → ℝ) :
    ((0 : Unit → ℝ), (0 : FiniteMeasure (Unit × Unit))) ∈ equilibriumSet Unit Unit 0 U c := by
  refine ⟨measurable_const, by simp, fun _ => Finset.univ, behavioral, fun _ => 0,
    behavioralAllocation, isPerturbation_behavioral, fun n => ⟨measurable_const, ?_,
      ae_of_all _ fun z => by simp, ?_, ae_of_all _ (utility_eq_iSup _ _)⟩,
    perturbationsConverge_behavioral, ?_, fun _ _ _ _ => tendsto_const_nhds⟩
  · rw [map_fst_behavioralAllocation]
    simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map,
      FiniteMeasure.toMeasure_zero, Measure.map_zero, zero_add]
  · have hcost : (fun w : (Unit ⊕ Unit) × Unit => extendedCost Unit Unit c w.2 w.1) =ᵐ[
        ((behavioralAllocation n : FiniteMeasure _) : Measure _)] 0 := by
      rw [toMeasure_behavioralAllocation]
      refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]
      rfl
    filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap
      (Prod.snd : (Unit ⊕ Unit) × Unit → Unit) inferInstance) hcost] with z hz
    rw [hz, condExp_zero]
    rfl
  · have h0 : ((0 : FiniteMeasure (Unit × Unit)).map
        fun z => ((Sum.inl z.1 : Unit ⊕ Unit), z.2)) = 0 := by
      apply FiniteMeasure.toMeasure_injective
      rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_zero, Measure.map_zero,
        FiniteMeasure.toMeasure_zero]
    rw [h0]
    exact tendsto_behavioralAllocation

-- The economy with a unit mass of consumers, utility `-p` and cost zero satisfies the assumptions
-- of the wanted specification.
private theorem unitMass_ne_zero : ((unitMass Unit () : FiniteMeasure Unit) : Measure Unit) ≠ 0 :=
  Measure.dirac_ne_zero

/-- With a unit mass of consumers, utility `-p` and cost zero, the zero price vector and the
allocation in which every consumer buys the contract are an equilibrium. -/
theorem zero_mem_equilibrium :
    ((0 : Unit → ℝ), unitMass (Unit × Unit) ((), ())) ∈
      (equilibrium Unit Unit (unitMass Unit ()) unitMass_ne_zero
        (fun _ p _ => -p) (fun _ _ => 0)
        (fun _ _ _ _ h => neg_lt_neg h) (fun _ _ => le_rfl)
        (continuous_neg.comp (continuous_snd.comp continuous_fst)) continuous_const 0
        (by
          rintro p p' - ⟨z, rfl⟩ ⟨z', rfl⟩ x x' _ -
          simp)).1 := by
  refine ((equilibrium _ _ _ _ _ _ _ _ _ _ _ _).2 _ _).2 ⟨measurable_const, ?_,
    fun _ => Finset.univ, behavioral, fun _ => 0,
    fun n => unitMass _ (Sum.inl (), ()) + behavioralAllocation n,
    isPerturbation_behavioral, fun n => ⟨measurable_const, ?_, ae_of_all _ fun z => by simp, ?_,
      ae_of_all _ (utility_eq_iSup _ _)⟩, perturbationsConverge_behavioral, ?_,
    fun _ _ _ _ => tendsto_const_nhds⟩
  · rw [toMeasure_unitMass, Measure.map_dirac' measurable_fst, toMeasure_unitMass]
  · rw [FiniteMeasure.toMeasure_add, Measure.map_add _ _ measurable_fst,
      map_fst_behavioralAllocation]
    simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map, toMeasure_unitMass,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_inl]
  · have hcost : (fun w : (Unit ⊕ Unit) × Unit => extendedCost Unit Unit (fun _ _ => 0) w.2 w.1)
        = 0 := by
      funext w
      rcases w with ⟨_ | _, _⟩ <;> rfl
    refine ae_of_all _ fun z => ?_
    rw [hcost, condExp_zero]
    rfl
  · have h := tendsto_behavioralAllocation.const_add
      (unitMass ((Unit ⊕ Unit) × Unit) (Sum.inl (), ()))
    rw [add_zero] at h
    convert h using 2
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_map, toMeasure_unitMass, toMeasure_unitMass,
      Measure.map_dirac' (f := fun z : Unit × Unit => (Sum.inl z.1, z.2))
        ((measurable_inl.comp measurable_fst).prodMk measurable_snd)]

/-- Under the assumptions of the wanted specification, its set of equilibria is `equilibriumSet`. -/
theorem equilibrium_eq_equilibriumSet (Θ X : Type*)
    [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : FiniteMeasure Θ) (hμ : (μ : Measure Θ) ≠ 0)
    (U : X → ℝ → Θ → ℝ) (c : X → Θ → ℝ)
    (hprice : ∀ (x : X) (θ : Θ), StrictAnti (fun p => U x p θ))
    (hcost : ∀ (x : X) (θ : Θ), 0 ≤ c x θ)
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2))
    (L : ℝ)
    (hL : ∀ (p p' : ℝ), p ≤ p' →
      p ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      p' ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      ∀ (x x' : X) (θ : Θ), U x p θ ≤ U x' p' θ → p' - p ≤ L * dist x x') :
    (equilibrium Θ X μ hμ U c hprice hcost hU hc L hL).1 = equilibriumSet Θ X μ U c :=
  rfl

end DomainsTest.Economics.PerfectCompetitionWithAdverseSelection
