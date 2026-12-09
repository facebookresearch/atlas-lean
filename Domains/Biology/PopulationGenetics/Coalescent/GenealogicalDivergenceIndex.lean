/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Bounds on the genealogical divergence index and its no-migration value

This module defines the genealogical divergence index `gdi`, the population-`A`
pair `pairA`, and the no-migration topology event `noMigrationTopology`, and proves
general probability bounds plus the no-migration multispecies coalescent value.

## Main results

* `WantedExt.Biology.GenealogicalDivergenceIndexWanted.gdi`: the index `(3 * P₁ - 1) / 2`.
* `WantedExt.Biology.GenealogicalDivergenceIndexWanted.pairA`: the `A` pair labels.
* `WantedExt.Biology.GenealogicalDivergenceIndexWanted.noMigrationTopology`: the topology event.
* `WantedExt.Biology.GenealogicalDivergenceIndexWanted.gdi_coalescent_spec`: bounds and value.

## References

* A. D. Leaché, T. Zhu, B. Rannala and Z. Yang, "The spectre of too many species",
  Systematic Biology 68(1) (2019), 168–181, "Heuristic Species Delimitation", Eqs. 5–7,
  https://doi.org/10.1093/sysbio/syy051.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace WantedExt.Biology.GenealogicalDivergenceIndexWanted

/-- The genealogical divergence index of a topology probability `P₁`, defined by
`gdi P₁ = (3 * P₁ - 1) / 2` (Eq. 6).
Source: Leaché, Zhu, Rannala and Yang (2019), Eq. 6, doi:10.1093/sysbio/syy051. -/
noncomputable def gdi (P₁ : ℝ) : ℝ := (3 * P₁ - 1) / 2

/-- The pair of samples from population `A`, with labels `0 = a₁`, `1 = a₂`, `2 = b`. -/
def pairA : LineagePair 3 := ⟨{0, 1}, by decide⟩

/-- The topology `((a₁,a₂),b)` in the no-migration two-population coalescent: the two
`A` lineages coalesce before the split, or reach the ancestor and merge there first. -/
def noMigrationTopology {Ω : Type*} (T : Ω → ℝ) (firstPair : Ω → LineagePair 3)
    (τAB : ℝ) : Set Ω :=
  {ω | T ω < τAB} ∪ ({ω | τAB ≤ T ω} ∩ {ω | firstPair ω = pairA})

private theorem exp_real_singleton (r x : ℝ) : (expMeasure r).real {x} = 0 := by
  have h0 : (expMeasure r) {x} = 0 := by
    unfold expMeasure gammaMeasure
    exact (withDensity_absolutelyContinuous _ _) Real.volume_singleton
  rw [Measure.real, h0, ENNReal.toReal_zero]

private theorem exp_real_Ici (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    (expMeasure r).real (Set.Ici x) = Real.exp (-(r * x)) := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hnull : NullSingletonClass (expMeasure r) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have h_cdf : (expMeasure r).real (Set.Iic x) = 1 - Real.exp (-(r * x)) := by
    have h1 : cdf (expMeasure r) x = (expMeasure r).real (Set.Iic x) := cdf_eq_real _ _
    have h2 : cdf (expMeasure r) x = if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0 :=
      cdf_expMeasure_eq hr x
    simp only [hx, ↓reduceIte] at h2
    rw [← h1, h2]
  have h_ae : Set.Iio x =ᵐ[expMeasure r] Set.Iic x := Iio_ae_eq_Iic
  have h_meas_eq : (expMeasure r) (Set.Iio x) = (expMeasure r) (Set.Iic x) :=
    measure_congr h_ae
  have h_real_eq : (expMeasure r).real (Set.Iio x) = (expMeasure r).real (Set.Iic x) := by
    rw [Measure.real, Measure.real, h_meas_eq]
  have h_compl : (expMeasure r).real (Set.Ici x) = 1 - (expMeasure r).real (Set.Iio x) := by
    have h1 : (Set.Iio x)ᶜ = Set.Ici x := Set.compl_Iio
    have h2 : (expMeasure r).real (Set.Iio x)ᶜ = 1 - (expMeasure r).real (Set.Iio x) :=
      probReal_compl_eq_one_sub measurableSet_Iio
    rw [h1] at h2
    exact h2
  rw [h_compl, h_real_eq, h_cdf]
  ring

private theorem unif_real_singleton_pairA :
    (uniformOn (Set.univ : Set (LineagePair 3))).real {pairA} = 1 / 3 := by
  have hcard : Fintype.card (LineagePair 3) = 3 := by
    rw [card_lineagePair]
    rfl
  have h1 : (uniformOn (Set.univ : Set (LineagePair 3))) {pairA}
      = Measure.count {pairA} / Fintype.card (LineagePair 3) := uniformOn_univ
  rw [hcard] at h1
  simp only [MeasurableSet.singleton, Measure.count_singleton', Nat.cast_ofNat, one_div] at h1
  rw [Measure.real, h1]
  simp

private theorem gdi_coalescent_spec_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (∀ (topology : Set Ω), MeasurableSet topology →
      μ.real topology ∈ Set.Icc (0 : ℝ) 1 ∧
      gdi (μ.real topology) ∈ Set.Icc (-(1 / 2 : ℝ)) 1) ∧
    (∀ (τAB θA : ℝ), 0 ≤ τAB → 0 < θA →
      ∀ (T : Ω → ℝ) (firstPair : Ω → LineagePair 3),
      Measurable T → Measurable firstPair →
      HasLaw T (expMeasure (2 / θA)) μ →
      HasLaw firstPair (uniformOn (Set.univ : Set (LineagePair 3))) μ →
      IndepFun T firstPair μ →
      μ.real {ω | τAB ≤ T ω} = Real.exp (-2 * τAB / θA) ∧
      μ.real {ω | T ω = τAB} = 0 ∧
      (let P₁ := μ.real (noMigrationTopology T firstPair τAB)
       P₁ = 1 - (2 / 3 : ℝ) * Real.exp (-2 * τAB / θA) ∧
       gdi P₁ = 1 - Real.exp (-2 * τAB / θA) ∧
       P₁ ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
       gdi P₁ ∈ Set.Icc (0 : ℝ) 1)) := by
  constructor
  · intro topology _
    constructor
    · constructor
      · exact MeasureTheory.measureReal_nonneg
      · exact MeasureTheory.measureReal_le_one
    · have h0 : 0 ≤ μ.real topology := MeasureTheory.measureReal_nonneg
      have h1 : μ.real topology ≤ 1 := MeasureTheory.measureReal_le_one
      constructor
      · unfold gdi
        linarith
      · unfold gdi
        linarith
  · intro τAB θA hτAB hθA T firstPair hT hFirstPair hTimeLaw hPairLaw hIndependent
    have hr : 0 < 2 / θA := by positivity
    have h_surv : μ.real {ω | τAB ≤ T ω} = Real.exp (-2 * τAB / θA) := by
      have h1 : μ.real {ω | τAB ≤ T ω} = (expMeasure (2 / θA)).real (Set.Ici τAB) :=
        hTimeLaw.measureReal_eq measurableSet_Ici
      rw [h1, exp_real_Ici _ _ hr hτAB]
      congr 1
      ring
    have h_sing : μ.real {ω | T ω = τAB} = 0 := by
      have h1 : μ.real {ω | T ω = τAB} = (expMeasure (2 / θA)).real {τAB} :=
        hTimeLaw.measureReal_eq (measurableSet_singleton _)
      rw [h1]
      exact exp_real_singleton _ _
    have hB_meas : MeasurableSet {ω | τAB ≤ T ω} := hT measurableSet_Ici
    have hC_meas : MeasurableSet {ω | firstPair ω = pairA} :=
      hFirstPair (measurableSet_singleton _)
    have hBC_meas : MeasurableSet ({ω | τAB ≤ T ω} ∩ {ω | firstPair ω = pairA}) :=
      hB_meas.inter hC_meas
    have h_compl_sets : {ω | τAB ≤ T ω}ᶜ = {ω | T ω < τAB} := by
      ext ω
      simp [not_le]
    have hA_eq : μ.real {ω | T ω < τAB} = 1 - μ.real {ω | τAB ≤ T ω} := by
      have h2 : μ.real {ω | τAB ≤ T ω}ᶜ = 1 - μ.real {ω | τAB ≤ T ω} :=
        probReal_compl_eq_one_sub hB_meas
      rw [h_compl_sets] at h2
      exact h2
    have hC_eq : μ.real {ω | firstPair ω = pairA} = 1 / 3 := by
      have h1 : μ.real {ω | firstPair ω = pairA}
          = (uniformOn (Set.univ : Set (LineagePair 3))).real {pairA} :=
        hPairLaw.measureReal_eq (measurableSet_singleton _)
      rw [h1]
      exact unif_real_singleton_pairA
    have h_indep_real : μ.real ({ω | τAB ≤ T ω} ∩ {ω | firstPair ω = pairA})
        = μ.real {ω | τAB ≤ T ω} * μ.real {ω | firstPair ω = pairA} := by
      have h_eq : μ ({ω | τAB ≤ T ω} ∩ {ω | firstPair ω = pairA})
          = μ {ω | τAB ≤ T ω} * μ {ω | firstPair ω = pairA} := by
        have h2 := hIndependent.measure_inter_preimage_eq_mul
          (Set.Ici τAB) ({pairA} : Set (LineagePair 3))
          measurableSet_Ici (measurableSet_singleton _)
        exact h2
      rw [Measure.real, Measure.real, Measure.real, h_eq, ENNReal.toReal_mul]
    have h_disj : Disjoint {ω | T ω < τAB}
        ({ω | τAB ≤ T ω} ∩ {ω | firstPair ω = pairA}) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp at h1 h2
      linarith
    have h_union : μ.real (noMigrationTopology T firstPair τAB)
        = μ.real {ω | T ω < τAB}
          + μ.real ({ω | τAB ≤ T ω} ∩ {ω | firstPair ω = pairA}) := by
      unfold noMigrationTopology
      exact measureReal_union h_disj hBC_meas
    have h_P1 : μ.real (noMigrationTopology T firstPair τAB)
        = 1 - (2 / 3 : ℝ) * Real.exp (-2 * τAB / θA) := by
      rw [h_union, hA_eq, h_indep_real, h_surv, hC_eq]
      ring
    have h_gdi : gdi (μ.real (noMigrationTopology T firstPair τAB))
        = 1 - Real.exp (-2 * τAB / θA) := by
      unfold gdi
      rw [h_P1]
      ring
    have h_exp_nonneg : 0 ≤ Real.exp (-2 * τAB / θA) := le_of_lt (Real.exp_pos _)
    have h_exp_le : Real.exp (-2 * τAB / θA) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have h_le : -2 * τAB / θA ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hθA)
        linarith
      exact h_le
    have h_P1_mem : μ.real (noMigrationTopology T firstPair τAB)
        ∈ Set.Icc (1 / 3 : ℝ) 1 := by
      constructor
      · rw [h_P1]
        linarith [h_exp_nonneg, h_exp_le]
      · rw [h_P1]
        linarith [h_exp_nonneg, h_exp_le]
    have h_gdi_mem : gdi (μ.real (noMigrationTopology T firstPair τAB))
        ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · rw [h_gdi]
        linarith [h_exp_nonneg, h_exp_le]
      · rw [h_gdi]
        linarith [h_exp_nonneg, h_exp_le]
    exact ⟨h_surv, h_sing, h_P1, h_gdi, h_P1_mem, h_gdi_mem⟩

set_option linter.unusedVariables false in
/-- **Bounds on the genealogical divergence index and its no-migration value.**
For any measurable topology event on a probability
space, its probability `P₁` lies in `[0,1]` and `gdi P₁` lies in `[-1/2,1]`. These are general
bounds; they assert no attainability under a migration model.

For the no-migration multispecies coalescent, sample `a₁,a₂` from population `A` and `b` from
population `B`. The split time `τAB ≥ 0` is in expected mutations per site and
`θA = 4 N_A μ_mut > 0`. The within-`A` coalescence time `T` has exponential rate `2 / θA` in
these units. Independently, the first ancestral coalescing pair is uniform over the three
unordered pairs of sample labels. These laws and measurable random variables specify the
clock and random-joining model; the topology event is `noMigrationTopology T firstPair τAB`.

The probability of surviving to the split is `exp (-2 * τAB / θA)`, and coalescence exactly
at the split has probability zero. Thus Eq. 7 gives
`P₁ = 1 - (2/3) * exp (-2 * τAB / θA)` and `gdi P₁ = 1 - exp (-2 * τAB / θA)`, with
`P₁ ∈ [1/3,1]` and `gdi P₁ ∈ [0,1]`. Probability normalization and measurability are explicit.
The species-delimitation thresholds and the 21-state migration computation are contextual.

Source: A. D. Leaché, T. Zhu, B. Rannala and Z. Yang, "The spectre of too many species",
Systematic Biology 68(1) (2019), 168–181, "Heuristic Species Delimitation", Eqs. 5–7,
https://doi.org/10.1093/sysbio/syy051. -/
public theorem gdi_coalescent_spec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (∀ (topology : Set Ω), MeasurableSet topology →
      μ.real topology ∈ Set.Icc (0 : ℝ) 1 ∧
      gdi (μ.real topology) ∈ Set.Icc (-(1 / 2 : ℝ)) 1) ∧
    (∀ (τAB θA : ℝ) (hτAB : 0 ≤ τAB) (hθA : 0 < θA)
      (T : Ω → ℝ) (firstPair : Ω → LineagePair 3)
      (hT : Measurable T) (hFirstPair : Measurable firstPair)
      (hTimeLaw : HasLaw T (expMeasure (2 / θA)) μ)
      (hPairLaw : HasLaw firstPair (uniformOn (Set.univ : Set (LineagePair 3))) μ)
      (hIndependent : IndepFun T firstPair μ),
      μ.real {ω | τAB ≤ T ω} = Real.exp (-2 * τAB / θA) ∧
      μ.real {ω | T ω = τAB} = 0 ∧
      (let P₁ := μ.real (noMigrationTopology T firstPair τAB)
       P₁ = 1 - (2 / 3 : ℝ) * Real.exp (-2 * τAB / θA) ∧
       gdi P₁ = 1 - Real.exp (-2 * τAB / θA) ∧
       P₁ ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
       gdi P₁ ∈ Set.Icc (0 : ℝ) 1)) := gdi_coalescent_spec_proof μ

end WantedExt.Biology.GenealogicalDivergenceIndexWanted
