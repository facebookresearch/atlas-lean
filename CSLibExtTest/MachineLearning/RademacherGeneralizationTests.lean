/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RademacherGeneralization

/-!
# Rademacher generalization bound tests

The uncountable threshold class on the reals exercises the population and
empirical bounds beyond finite and countable classes, through the rational
separability supplier. A constant class with equal endpoints has vanishing gap
and population complexity. The empty index type and a confidence parameter of
two exercise the vacuous cases. A two-element class goes through the finite
Massart corollary with its explicit rate, and a singleton class through the
covering corollary as an end-to-end bridge to the covering supplier. A boolean
ERM rule exercises both ERM bounds. A rejection control shows the population
bound fails at sample size zero without its positive-size hypothesis. The
concentration of the uniform deviation runs on the threshold class, whose gap is
measurable by pointwise separability, and both uniform deviations of a countable
class are measurable, so the two-sided bound applies to it with no measurability
hypothesis.
-/

namespace Cslib.MachineLearning.Rademacher

open Real MeasureTheory
open scoped NNReal

/-! Threshold class -/

/-- Threshold functions on the reals. -/
private noncomputable def thresholdFun : ℝ → ℝ → ℝ := fun t z => if z ≤ t then 1 else 0

private lemma thresholdFun_measurable (t : ℝ) : Measurable (thresholdFun t) := by
  show Measurable fun z : ℝ => if z ≤ t then (1 : ℝ) else 0
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const

private lemma thresholdFun_mem_Icc (t z : ℝ) :
    thresholdFun t z ∈ Set.Icc (0 : ℝ) 1 := by
  show (if z ≤ t then (1 : ℝ) else 0) ∈ Set.Icc 0 1
  by_cases hz : z ≤ t
  · rw [ite_eq_left hz]
    exact ⟨zero_le_one, le_refl 1⟩
  · rw [ite_eq_right hz]
    exact ⟨le_refl 0, zero_le_one⟩

/-- The population bound on the uncountable threshold class. -/
example (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) : 1 - δ ≤
    (Measure.pi fun _ : Fin n => (Measure.dirac 0 : Measure ℝ)).real
      {S | ∀ t : ℝ, ∫ z, thresholdFun t z ∂(Measure.dirac 0 : Measure ℝ) ≤
        (n : ℝ)⁻¹ * ∑ k, thresholdFun t (S k) +
          2 * populationRademacher (Measure.dirac 0 : Measure ℝ) thresholdFun n +
          (1 - 0) * √(log (1 / δ) / (2 * n))} :=
  rademacher_generalization_population_highProb (Measure.dirac 0 : Measure ℝ)
    (fun t => thresholdFun_measurable t) thresholdFun_mem_Icc
    MathlibExt.Probability.UniformLawsWanted.pointwiseSeparable_threshold hn hδ

/-- The empirical bound on the uncountable threshold class. -/
example (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) : 1 - δ ≤
    (Measure.pi fun _ : Fin n => (Measure.dirac 0 : Measure ℝ)).real
      {S | ∀ t : ℝ, ∫ z, thresholdFun t z ∂(Measure.dirac 0 : Measure ℝ) ≤
        (n : ℝ)⁻¹ * ∑ k, thresholdFun t (S k) +
          2 * rademacherComplexity (sampleValues (Set.range thresholdFun) S) +
          3 * (1 - 0) * √(log (2 / δ) / (2 * n))} :=
  rademacher_generalization_empirical_highProb (Measure.dirac 0 : Measure ℝ)
    (fun t => thresholdFun_measurable t) thresholdFun_mem_Icc
    MathlibExt.Probability.UniformLawsWanted.pointwiseSeparable_threshold hn hδ

/-! Constant class -/

/-- The range of the constant-zero class is a singleton. -/
private lemma constRange_singleton :
    Set.range (fun _ : Unit => fun _ : ℝ => (0:ℝ)) = {(fun _ : ℝ => (0:ℝ))} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro hf
    exact ⟨(), hf.symm⟩

/-- The sample values of the constant-zero class form a singleton. -/
private lemma constSampleValues_singleton {n : ℕ} (S : Fin n → ℝ) :
    sampleValues (Set.range (fun _ : Unit => fun _ : ℝ => (0:ℝ))) S =
      {(fun _ : Fin n => (0:ℝ))} := by
  unfold sampleValues
  rw [constRange_singleton, Set.image_singleton]

/-- The gap of a constant class with equal endpoints vanishes. -/
example (S : Fin 2 → ℝ) :
    supOneSidedGap (Measure.dirac 0 : Measure ℝ)
      (fun _ : Unit => fun _ : ℝ => (0:ℝ)) S = 0 := by
  show (⨆ _ : Unit, ((∫ _ : ℝ, (0:ℝ) ∂(Measure.dirac 0 : Measure ℝ)) -
    (↑(2:ℕ))⁻¹ * ∑ k, (0:ℝ))) = 0
  rw [ciSup_const]
  simp

/-- The population complexity of a constant class vanishes. -/
example : populationRademacher (Measure.dirac 0 : Measure ℝ)
    (fun _ : Unit => fun _ : ℝ => (0:ℝ)) 2 = 0 := by
  have hR0 : ∀ S : Fin 2 → ℝ, rademacherComplexity
      (sampleValues (Set.range (fun _ : Unit => fun _ : ℝ => (0:ℝ))) S) = 0 := by
    intro S
    rw [constSampleValues_singleton S, rademacherComplexity_singleton]
  show (∫ S, rademacherComplexity (sampleValues
    (Set.range (fun _ : Unit => fun _ : ℝ => (0:ℝ))) S) ∂(Measure.pi fun _ :
    Fin 2 => (Measure.dirac 0 : Measure ℝ))) = 0
  simp only [hR0]
  simp

/-! Empty index and large confidence -/

/-- The population bound over an empty class, even at confidence `δ = 2`. -/
example (n : ℕ) (hn : 0 < n) : (1 : ℝ) - 2 ≤
    (Measure.pi fun _ : Fin n => (Measure.dirac 0 : Measure ℝ)).real
      {S | ∀ i : Empty, ∫ z, (fun _ : Empty => fun _ : ℝ => (0:ℝ)) i z
        ∂(Measure.dirac 0 : Measure ℝ) ≤
        (n : ℝ)⁻¹ * ∑ k, (fun _ : Empty => fun _ : ℝ => (0:ℝ)) i (S k) +
          2 * populationRademacher (Measure.dirac 0 : Measure ℝ)
            (fun _ : Empty => fun _ : ℝ => (0:ℝ)) n +
          (1 - 0) * √(log (1 / 2) / (2 * n))} :=
  rademacher_generalization_population_highProb (Measure.dirac 0 : Measure ℝ)
    (fun i => False.elim (IsEmpty.false i))
    (fun i => False.elim (IsEmpty.false i))
    ⟨∅, Set.countable_empty, fun i => False.elim (IsEmpty.false i)⟩ hn
    (show (0:ℝ) < 2 by norm_num)

/-! Two-element finite class -/

/-- Boolean loss on real outcomes. -/
private def boolLossR : Bool → ℝ → ℝ := fun b _ => if b then 1 else 0

private lemma boolLossR_measurable (b : Bool) : Measurable (boolLossR b) := by
  show Measurable fun _ : ℝ => if b then (1 : ℝ) else 0
  exact measurable_const

private lemma boolLoss_mem_Icc (b : Bool) (z : ℝ) :
    boolLossR b z ∈ Set.Icc (0:ℝ) 1 := by
  show (if b then (1:ℝ) else 0) ∈ Set.Icc 0 1
  cases b
  · show (0:ℝ) ∈ Set.Icc 0 1
    exact ⟨le_refl 0, zero_le_one⟩
  · show (1:ℝ) ∈ Set.Icc 0 1
    exact ⟨zero_le_one, le_refl 1⟩

/-- Two-element class through the finite-class corollary, with the explicit rate. -/
example (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) : 1 - δ ≤
    (Measure.pi fun _ : Fin n => (Measure.dirac 0 : Measure ℝ)).real
      {S | ∀ b : Bool, ∫ z, boolLossR b z
        ∂(Measure.dirac 0 : Measure ℝ) ≤
        (n : ℝ)⁻¹ * ∑ k, boolLossR b (S k) +
          2 * √(2 * log 2 / n) +
          √(log (1 / δ) / (2 * n))} := by
  have h := rademacher_generalization_finite_highProb (Measure.dirac 0 : Measure ℝ)
    (fun b => boolLossR_measurable b) boolLoss_mem_Icc hn hδ
  have h2 : Fintype.card Bool = 2 := by decide
  rw [h2] at h
  norm_cast at h ⊢

/-! Covering bridge -/

/-- Singleton class through the covering corollary. -/
example (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) : 1 - δ ≤
    (Measure.pi fun _ : Fin n => (Measure.dirac 0 : Measure ℝ)).real
      {S | ∀ i : Unit, ∫ z, (fun _ : Unit => fun _ : ℝ => (0:ℝ)) i z
        ∂(Measure.dirac 0 : Measure ℝ) ≤
        (n : ℝ)⁻¹ * ∑ k, (fun _ : Unit => fun _ : ℝ => (0:ℝ)) i (S k) +
          2 * (((0:ℝ≥0):ℝ) + 1 * √(2 * log 1 / n)) +
          2 * 1 * √(log (1 / δ) / (2 * n))} := by
  have hF : ∀ i : Unit, Measurable ((fun _ : Unit => fun _ : ℝ => (0:ℝ)) i) := by
    intro i
    show Measurable (fun _ : ℝ => (0:ℝ))
    exact measurable_const
  have hB : ∀ i : Unit, ∀ z : ℝ,
      |(fun _ : Unit => fun _ : ℝ => (0:ℝ)) i z| ≤ (1:ℝ) := by
    intro i z
    show |(0:ℝ)| ≤ (1:ℝ)
    rw [abs_zero]
    exact zero_le_one
  have hcov : ∀ S : Fin n → ℝ, empiricalCoveringNumber (0 : ℝ≥0)
      (sampleValues (Set.range (fun _ : Unit => fun _ : ℝ => (0:ℝ))) S) ≤
      ((1 : ℕ) : ℕ∞) := by
    intro S
    rw [constSampleValues_singleton S]
    have hN : empiricalCoveringNumber (0 : ℝ≥0)
        ({(fun _ : Fin n => (0:ℝ))} : Set (Fin n → ℝ)) = 1 := by
      simp [empiricalCoveringNumber]
    rw [hN]
    decide
  have h := rademacher_generalization_covering_highProb
    (Measure.dirac 0 : Measure ℝ) hF hB
    ⟨Set.univ, Set.countable_univ, fun i => ⟨fun _ => i, fun _ => Set.mem_univ i,
      fun _ => tendsto_const_nhds⟩⟩ hn hcov hδ
  simpa using h

/-! Boolean ERM -/

/-- Boolean loss depending only on the hypothesis. -/
private def boolLoss : Bool → Bool → ℝ := fun b _ => if b then 1 else 0

/-- The always-`false` ERM rule. -/
private def ermFalse {n : ℕ} : (Fin n → Bool) → Bool := fun _ => false

private lemma boolLoss_measurable (b : Bool) : Measurable (boolLoss b) := by
  show Measurable fun _ : Bool => if b then (1 : ℝ) else 0
  exact measurable_const

private lemma boolLoss_mem_Icc_bool (b z : Bool) :
    boolLoss b z ∈ Set.Icc (0 : ℝ) 1 := by
  show (if b then (1:ℝ) else 0) ∈ Set.Icc 0 1
  cases b
  · show (0:ℝ) ∈ Set.Icc 0 1
    exact ⟨le_refl 0, zero_le_one⟩
  · show (1:ℝ) ∈ Set.Icc 0 1
    exact ⟨zero_le_one, le_refl 1⟩

private lemma ermFalse_isERM {n : ℕ} (S : Fin n → Bool) (j : Bool) :
    (n : ℝ)⁻¹ * ∑ k, boolLoss (ermFalse S) (S k) ≤
      (n : ℝ)⁻¹ * ∑ k, boolLoss j (S k) := by
  have hL : (n : ℝ)⁻¹ * ∑ k, boolLoss (ermFalse S) (S k) = 0 := by
    have h0 : ∀ k, boolLoss (ermFalse S) (S k) = (0:ℝ) := fun k => rfl
    simp_rw [h0]
    simp
  have hR : (0:ℝ) ≤ (n : ℝ)⁻¹ * ∑ k, boolLoss j (S k) := by
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    apply Finset.sum_nonneg
    intro k _
    show (0:ℝ) ≤ (if j then (1:ℝ) else 0)
    cases j
    · show (0:ℝ) ≤ (0:ℝ)
      exact le_refl 0
    · show (0:ℝ) ≤ (1:ℝ)
      exact zero_le_one
  linarith [hL, hR]

/-- Boolean ERM rule through the expected excess-risk bound. -/
example (n : ℕ) (hn : 0 < n) :
    (∫ S, ((∫ z, boolLoss (ermFalse S) z ∂(Measure.dirac true : Measure Bool)) -
      ∫ z, boolLoss true z ∂(Measure.dirac true : Measure Bool))
      ∂(Measure.pi fun _ : Fin n => (Measure.dirac true : Measure Bool))) ≤
      2 * populationRademacher (Measure.dirac true : Measure Bool) boolLoss
        n := by
  have hA_meas : AEStronglyMeasurable
      (fun S : Fin n → Bool => ∫ z, boolLoss (ermFalse S) z
        ∂(Measure.dirac true : Measure Bool))
      (Measure.pi fun _ : Fin n => (Measure.dirac true : Measure Bool)) := by
    show AEStronglyMeasurable
      (fun _ : Fin n → Bool => ∫ _ : Bool, (0:ℝ)
        ∂(Measure.dirac true : Measure Bool)) _
    exact aestronglyMeasurable_const
  exact integral_erm_excessRisk_le_two_mul_populationRademacher
    (Measure.dirac true : Measure Bool) (fun b => boolLoss_measurable b)
    boolLoss_mem_Icc_bool
    ⟨Set.univ, Set.countable_univ, fun b => ⟨fun _ => b, fun _ => Set.mem_univ b,
      fun _ => tendsto_const_nhds⟩⟩ hn ermFalse ermFalse_isERM hA_meas true

/-- Boolean ERM rule through the empirical excess-risk bound. -/
example (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => (Measure.dirac true : Measure Bool)).real
      {S | ∃ ĥ : Bool, (∀ j, (n : ℝ)⁻¹ * ∑ k, boolLoss ĥ (S k) ≤
        (n : ℝ)⁻¹ * ∑ k, boolLoss j (S k)) ∧
        2 * rademacherComplexity (sampleValues (Set.range boolLoss) S) +
          4 * (1 - 0) * √(log (3 / δ) / (2 * n)) <
          (∫ z, boolLoss ĥ z ∂(Measure.dirac true : Measure Bool)) -
          (∫ z, boolLoss true z ∂(Measure.dirac true : Measure Bool))} ≤ δ :=
  rademacher_erm_excessRisk_empirical_highProb (Measure.dirac true : Measure Bool)
    (fun b => boolLoss_measurable b) boolLoss_mem_Icc_bool
    ⟨Set.univ, Set.countable_univ, fun b => ⟨fun _ => b, fun _ => Set.mem_univ b,
      fun _ => tendsto_const_nhds⟩⟩ hn hδ true

/-! Rejection control -/

/-- The population bound fails at sample size zero. -/
example : ¬ (1 - (1:ℝ) / 2 ≤
    (Measure.pi fun _ : Fin 0 => (Measure.dirac 0 : Measure ℝ)).real
      {S | ∀ i : Unit, ∫ z, (fun _ : Unit => fun _ : ℝ => (1:ℝ)) i z
        ∂(Measure.dirac 0 : Measure ℝ) ≤
        ((0:ℕ):ℝ)⁻¹ * ∑ k, (fun _ : Unit => fun _ : ℝ => (1:ℝ)) i (S k) +
          2 * populationRademacher (Measure.dirac 0 : Measure ℝ)
            (fun _ : Unit => fun _ : ℝ => (1:ℝ)) 0 +
          (1 - 0) * √(log (1 / ((1:ℝ) / 2)) / (2 * (0:ℕ)))}) := by
  have hE : (∫ z : ℝ, (1:ℝ) ∂(Measure.dirac 0 : Measure ℝ)) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hemp : ((0:ℕ):ℝ)⁻¹ * ∑ k : Fin 0, (1:ℝ) = 0 := by
    rw [Nat.cast_zero, inv_zero, zero_mul]
  have hR0 : ∀ S : Fin 0 → ℝ, rademacherComplexity
      (sampleValues (Set.range (fun _ : Unit => fun _ : ℝ => (1:ℝ))) S) = 0 := by
    intro S
    unfold rademacherComplexity
    rw [Nat.cast_zero, inv_zero, zero_mul]
  have hRn : populationRademacher (Measure.dirac 0 : Measure ℝ)
      (fun _ : Unit => fun _ : ℝ => (1:ℝ)) 0 = 0 := by
    show (∫ S, rademacherComplexity (sampleValues
      (Set.range (fun _ : Unit => fun _ : ℝ => (1:ℝ))) S) ∂(Measure.pi fun _ :
      Fin 0 => (Measure.dirac 0 : Measure ℝ))) = 0
    simp only [hR0]
    simp
  have hdev : (1 - (0:ℝ)) * √(log (1 / ((1:ℝ) / 2)) / (2 * (0:ℕ))) = 0 := by
    simp
  have hev : {S : Fin 0 → ℝ | ∀ i : Unit,
      ∫ z, (fun _ : Unit => fun _ : ℝ => (1:ℝ)) i z
        ∂(Measure.dirac 0 : Measure ℝ) ≤
        ((0:ℕ):ℝ)⁻¹ * ∑ k, (fun _ : Unit => fun _ : ℝ => (1:ℝ)) i (S k) +
          2 * populationRademacher (Measure.dirac 0 : Measure ℝ)
            (fun _ : Unit => fun _ : ℝ => (1:ℝ)) 0 +
          (1 - 0) * √(log (1 / ((1:ℝ) / 2)) / (2 * (0:ℕ)))} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS
    have h1 := hS ()
    beta_reduce at h1
    rw [hE, hemp, hRn, hdev] at h1
    norm_num at h1
  rw [hev, measureReal_empty]
  norm_num

/-! Concentration of the uniform deviations -/

/-- The concentration of the uniform deviation on the uncountable threshold class. -/
example (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : δ ∈ Set.Ioc 0 1) : 1 - δ ≤
    (Measure.pi fun _ : Fin n => (Measure.dirac 0 : Measure ℝ)).real
      {S | supOneSidedGap (Measure.dirac 0 : Measure ℝ) thresholdFun S ≤
        (∫ S', supOneSidedGap (Measure.dirac 0 : Measure ℝ) thresholdFun S'
          ∂(Measure.pi fun _ : Fin n => (Measure.dirac 0 : Measure ℝ))) +
          1 * √(log (1 / δ) / (2 * n))} :=
  supOneSidedGap_le_integral_add_highProb (Measure.dirac 0 : Measure ℝ) one_pos
    (fun t => thresholdFun_measurable t) thresholdFun_mem_Icc hn
    (measurable_supOneSidedGap_of_pointwiseSeparable _ (fun t => thresholdFun_measurable t)
      thresholdFun_mem_Icc MathlibExt.Probability.UniformLawsWanted.pointwiseSeparable_threshold)
    hδ

/-- Both uniform deviations of a countable class are measurable functions of the sample. -/
private lemma measurable_uniformDeviations_of_countable {Z ι : Type*} [MeasurableSpace Z]
    [Countable ι] (P : Measure Z) {F : ι → Z → ℝ} (hF : ∀ i, Measurable (F i)) (n : ℕ) :
    Measurable (supOneSidedGap P F (n := n)) ∧
      Measurable fun S : Fin n → Z => ⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S k) - ∫ z, F i z ∂P) := by
  have hsum : ∀ i, Measurable fun S : Fin n → Z => (n : ℝ)⁻¹ * ∑ k, F i (S k) := fun i =>
    (Finset.measurable_sum _ fun k _ => (hF i).comp (measurable_pi_apply k)).const_mul _
  exact ⟨Measurable.iSup fun i => measurable_const.sub (hsum i),
    Measurable.iSup fun i => (hsum i).sub measurable_const⟩

/-- The two-sided bound for a countable class, with no measurability hypothesis. -/
example {Z ι : Type*} [MeasurableSpace Z] [Countable ι] (P : Measure Z)
    [IsProbabilityMeasure P] {F : ι → Z → ℝ} (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc 0 1) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) : 1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂(Measure.pi fun _ : Fin n => P)) +
            1 * √(log (2 / δ) / (2 * n)) ∧
        (⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S k) - ∫ z, F i z ∂P)) ≤
          (∫ S', (⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S' k) - ∫ z, F i z ∂P))
            ∂(Measure.pi fun _ : Fin n => P)) + 1 * √(log (2 / δ) / (2 * n))} :=
  supOneSidedGap_two_sided_highProb P one_pos hF hbound hn
    (measurable_uniformDeviations_of_countable P hF n).1
    (measurable_uniformDeviations_of_countable P hF n).2 hδ

#print axioms measurable_supOneSidedGap_of_pointwiseSeparable
#print axioms measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable
#print axioms integral_supOneSidedGap_le_two_mul_populationRademacher
#print axioms integral_erm_excessRisk_le_two_mul_populationRademacher
#print axioms populationRademacher_le_empirical_add_highProb
#print axioms rademacher_generalization_population_highProb
#print axioms rademacher_generalization_empirical_highProb
#print axioms rademacher_erm_excessRisk_empirical_highProb
#print axioms rademacher_generalization_finite_highProb
#print axioms rademacher_generalization_covering_highProb
#print axioms supOneSidedGap_le_integral_add_highProb
#print axioms supOneSidedGap_two_sided_highProb

end Cslib.MachineLearning.Rademacher
