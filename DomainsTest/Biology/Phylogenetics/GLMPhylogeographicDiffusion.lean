/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GLMPhylogeographicDiffusion

/-!
# Tests for the GLM parameterization of discrete phylogeographic diffusion

Non-vacuity witness on two locations with one included predictor (`β = 1`, predictors zero,
`μ = 2`): the scaled generator is a rate matrix, its jump rate `0 → 1` is strictly positive,
its first row sums to zero, and a unit increase of the predictor scales the jump rate `0 → 1`
by `exp 1`. For a fair-coin prior the inclusion Bayes factor equals the posterior inclusion
odds; with prior `q = 1/3` it equals the posterior odds divided by the prior odds
`q / (1 - q) = 1/2`. With predictor value `2` on the ordered pair `(0, 1)` the jump rate
`0 → 1` is `2 * exp 2`, and a unit increase scales it by `exp 1`. On `Bool` with prior
`q = 1/3`, the identity indicator and the trivial observation, the inclusion Bayes factor
is `1`. On `Bool × Bool` with an informative observation depending on both coordinates, the
inclusion Bayes factor is `2`: posterior odds `1` over prior odds `1 / 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.GLMPhylogeographicDiffusion

open WantedExt.Biology.GLMPhylogeographicDiffusionWanted
open MathlibExt.Biology.Phylogenetics.SubstitutionModels
open scoped BigOperators

/-- Test coefficients: a single predictor with `β = 1`. -/
def βex : Fin 1 → ℝ := fun _ => 1

/-- Test inclusions: the predictor is included. -/
def δex : Fin 1 → Bool := fun _ => true

/-- Test predictors: all zero on two locations. -/
def xex : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ => 0

/-- Test predictors: `2` on the ordered pair `(0, 1)`, `0` elsewhere. -/
def xpos : Fin 2 → Fin 2 → Fin 1 → ℝ :=
  fun a b k => if a = 0 ∧ b = 1 ∧ k = 0 then 2 else 0

/-- The predictor on the ordered pair `(0, 1)` is `2`. -/
theorem xpos_apply : xpos 0 1 0 = 2 := by
  simp [xpos]

/-- Fair-coin prior inclusion probability. -/
noncomputable def qHalf : unitInterval := ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Coercion of the fair-coin prior. -/
theorem qHalf_coe : (qHalf : ℝ) = 1 / 2 := rfl

/-- Asymmetric prior inclusion probability. -/
noncomputable def qThird : unitInterval := ⟨1 / 3, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Coercion of the asymmetric prior. -/
theorem qThird_coe : (qThird : ℝ) = 1 / 3 := rfl

/-- Prior odds of the asymmetric prior: `q / (1 - q) = 1 / 2`. -/
theorem qThird_odds : (qThird : ℝ) / (1 - (qThird : ℝ)) = 1 / 2 := by
  rw [qThird_coe]
  norm_num

-- Non-vacuity witness: the scaled GLM generator is a rate matrix.
example : IsRateMatrix ((2 : ℝ) • glmRelativeRate βex δex xex) :=
  ((glm_parameterization_properties.{0, 0, 0} (2 : ℝ) (by norm_num) βex xex).1 δex).1

-- The jump rate `0 → 1` is strictly positive.
example : 0 < ((2 : ℝ) • glmRelativeRate βex δex xex) 0 1 :=
  ((glm_parameterization_properties.{0, 0, 0} (2 : ℝ) (by norm_num) βex xex).1 δex).2.1 0 1
    (by decide)

-- The first row sums to zero.
example : ∑ j, ((2 : ℝ) • glmRelativeRate βex δex xex) 0 j = 0 :=
  ((glm_parameterization_properties.{0, 0, 0} (2 : ℝ) (by norm_num) βex xex).1 δex).2.2 0

-- A unit increase of the included predictor scales the jump rate `0 → 1` by `exp 1`.
example : ((2 : ℝ) • glmRelativeRate βex δex (unitIncrease xex 0 1 0)) 0 1
    = Real.exp 1 * ((2 : ℝ) • glmRelativeRate βex δex xex) 0 1 :=
  (glm_parameterization_properties.{0, 0, 0} (2 : ℝ) (by norm_num) βex xex).2.1 δex 0 1 0
    (by decide) rfl

-- With predictor value `2`, the jump rate `0 → 1` is `2 * exp 2`.
example : ((2 : ℝ) • glmRelativeRate βex δex xpos) 0 1 = 2 * Real.exp 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hδ : δex (0 : Fin 1) = true := rfl
  have hβ : βex (0 : Fin 1) = 1 := rfl
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [glmRelativeRate, gtrRate, Matrix.of_apply]
  rw [ite_eq_right h01, mul_one]
  congr 1
  simp [hδ, hβ, xpos_apply]

-- A unit increase scales the nonzero jump rate `0 → 1` by `exp 1`.
example : ((2 : ℝ) • glmRelativeRate βex δex (unitIncrease xpos 0 1 0)) 0 1
    = Real.exp 1 * ((2 : ℝ) • glmRelativeRate βex δex xpos) 0 1 :=
  (glm_parameterization_properties.{0, 0, 0} (2 : ℝ) (by norm_num) βex xpos).2.1 δex 0 1 0
    (by decide) rfl

/-- With a fair-coin prior the inclusion Bayes factor is the posterior inclusion odds. -/
theorem bayesFactor_symmetricPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (δ : Fin 1 → Ω → Bool) (D : Set Ω)
    (hδ : ∀ p, Measurable (δ p)) (hindep : iIndepFun δ P)
    (hlaw : ∀ p, HasLaw (δ p) (bernoulliMeasure true false qHalf) P)
    (hD : MeasurableSet D) (hDpos : P D ≠ 0) (p : Fin 1)
    (hpos : 0 < (cond P D).real {ω | δ p ω = false}) :
    inclusionBayesFactor P (δ p) D
      = (cond P D).real {ω | δ p ω = true} / (cond P D).real {ω | δ p ω = false} := by
  have hq0 : (0 : ℝ) < (qHalf : ℝ) := by rw [qHalf_coe]; norm_num
  have hq1 : (qHalf : ℝ) < 1 := by rw [qHalf_coe]; norm_num
  have h := (glm_parameterization_properties.{0, 0, _} (1 : ℝ) (by norm_num) βex xex).2.2
    P δ qHalf D hδ hindep hlaw hq0 hq1 hD hDpos p hpos
  rw [qHalf_coe] at h
  norm_num at h
  exact h

/-- With prior `q = 1/3` the inclusion Bayes factor is the posterior inclusion odds
divided by the prior odds `q / (1 - q) = 1 / 2`. -/
theorem bayesFactor_asymmetricPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (δ : Fin 1 → Ω → Bool) (D : Set Ω)
    (hδ : ∀ p, Measurable (δ p)) (hindep : iIndepFun δ P)
    (hlaw : ∀ p, HasLaw (δ p) (bernoulliMeasure true false qThird) P)
    (hD : MeasurableSet D) (hDpos : P D ≠ 0) (p : Fin 1)
    (hpos : 0 < (cond P D).real {ω | δ p ω = false}) :
    inclusionBayesFactor P (δ p) D
      = ((cond P D).real {ω | δ p ω = true} / (cond P D).real {ω | δ p ω = false}) / (1 / 2) := by
  have hq0 : (0 : ℝ) < (qThird : ℝ) := by rw [qThird_coe]; norm_num
  have hq1 : (qThird : ℝ) < 1 := by rw [qThird_coe]; norm_num
  have h := (glm_parameterization_properties.{0, 0, _} (1 : ℝ) (by norm_num) βex xex).2.2
    P δ qThird D hδ hindep hlaw hq0 hq1 hD hDpos p hpos
  rw [qThird_odds] at h
  exact h

/-- Concrete witness indicators on `Bool`: the identity. -/
def δwitness : Fin 1 → Bool → Bool := fun _ => id

/-- On `Bool` with prior `q = 1/3`, the identity indicator and the trivial observation,
the inclusion Bayes factor is `1`: posterior and prior odds coincide. -/
theorem bayesFactor_concrete :
    inclusionBayesFactor (bernoulliMeasure true false qThird) (δwitness 0) Set.univ = 1 := by
  have hq0 : (0 : ℝ) < (qThird : ℝ) := by rw [qThird_coe]; norm_num
  have hq1 : (qThird : ℝ) < 1 := by rw [qThird_coe]; norm_num
  have hδ : ∀ p, Measurable (δwitness p) := fun p => measurable_id
  have hindep : iIndepFun δwitness (bernoulliMeasure true false qThird) :=
    iIndepFun.of_subsingleton
  have hlaw : ∀ p, HasLaw (δwitness p) (bernoulliMeasure true false qThird)
      (bernoulliMeasure true false qThird) := fun p => HasLaw.id
  have hD : MeasurableSet (Set.univ : Set Bool) := MeasurableSet.univ
  have hDpos : bernoulliMeasure true false qThird (Set.univ : Set Bool) ≠ 0 := by simp
  have hT : MeasurableSet {x : Bool | x = true} := measurableSet_singleton true
  have hF : MeasurableSet {x : Bool | x = false} := measurableSet_singleton false
  have hPT : (bernoulliMeasure true false qThird).real {ω | δwitness 0 ω = true}
      = (qThird : ℝ) :=
    ((hlaw 0).measureReal_eq (p := fun x : Bool => x = true) hT).trans
      (bernoulliMeasure_real_apply_of_mem_of_notMem qThird hT rfl (by simp))
  have hPF : (bernoulliMeasure true false qThird).real {ω | δwitness 0 ω = false}
      = 1 - (qThird : ℝ) :=
    ((hlaw 0).measureReal_eq (p := fun x : Bool => x = false) hF).trans
      (bernoulliMeasure_real_apply_of_notMem_of_mem qThird hF (by simp) rfl)
  have hpos : 0 < (cond (bernoulliMeasure true false qThird) Set.univ).real
      {ω | δwitness 0 ω = false} := by
    rw [cond_univ, hPF, qThird_coe]
    norm_num
  have h := (glm_parameterization_properties.{0, 0, _} (1 : ℝ) (by norm_num) βex xex).2.2
    (bernoulliMeasure true false qThird) δwitness qThird Set.univ
    hδ hindep hlaw hq0 hq1 hD hDpos 0 hpos
  rw [cond_univ, hPT, hPF, qThird_coe] at h
  exact h.trans (by norm_num)

/-- Product prior on `Bool × Bool`: `q = 1/3` on the first coordinate and a fair coin
on the second. -/
noncomputable abbrev Pprod : Measure (Bool × Bool) :=
  (bernoulliMeasure true false qThird).prod (bernoulliMeasure true false qHalf)

/-- Inclusion indicators on `Bool × Bool`: the first-coordinate projection. -/
def δprod : Fin 1 → (Bool × Bool) → Bool := fun _ => Prod.fst

/-- Informative observation on `Bool × Bool`: the first or the second coordinate is `true`. -/
def Dinf : Set (Bool × Bool) := {ω | ω.1 = true ∨ ω.2 = true}

/-- On `Bool × Bool` with prior `q = 1/3` on the first coordinate and the informative
observation `Dinf`, which depends on both coordinates, the inclusion Bayes factor is `2`:
the posterior inclusion odds are `1`, different from the prior odds `1 / 2`. -/
theorem bayesFactor_informative :
    inclusionBayesFactor Pprod (δprod 0) Dinf = 2 ∧
    (cond Pprod Dinf).real {ω | δprod 0 ω = true} /
      (cond Pprod Dinf).real {ω | δprod 0 ω = false} = 1 := by
  have hFb : MeasurableSet {x : Bool | x = false} := measurableSet_singleton false
  have hTb : MeasurableSet {x : Bool | x = true} := measurableSet_singleton true
  have hP1F : (bernoulliMeasure true false qThird).real {x : Bool | x = false} = 2 / 3 := by
    have h : (bernoulliMeasure true false qThird).real {x : Bool | x = false}
        = 1 - (qThird : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem qThird hFb (by simp) rfl
    rw [qThird_coe] at h
    linarith
  have hP1T : (bernoulliMeasure true false qThird).real {x : Bool | x = true} = 1 / 3 := by
    have h : (bernoulliMeasure true false qThird).real {x : Bool | x = true} = (qThird : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem qThird hTb rfl (by simp)
    rw [qThird_coe] at h
    linarith
  have hP2F : (bernoulliMeasure true false qHalf).real {x : Bool | x = false} = 1 / 2 := by
    have h : (bernoulliMeasure true false qHalf).real {x : Bool | x = false}
        = 1 - (qHalf : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem qHalf hFb (by simp) rfl
    rw [qHalf_coe] at h
    linarith
  have hP2T : (bernoulliMeasure true false qHalf).real {x : Bool | x = true} = 1 / 2 := by
    have h : (bernoulliMeasure true false qHalf).real {x : Bool | x = true} = (qHalf : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem qHalf hTb rfl (by simp)
    rw [qHalf_coe] at h
    linarith
  have hsingF : ({false} : Set Bool) = {x | x = false} := by ext x; simp
  have hsingT : ({true} : Set Bool) = {x | x = true} := by ext x; simp
  have hF : {ω : Bool × Bool | δprod 0 ω = false} = {ω | ω.1 = false} := rfl
  have hT : {ω : Bool × Bool | δprod 0 ω = true} = {ω | ω.1 = true} := rfl
  have hD_eq : Dinf = {(false, false)}ᶜ := by
    ext ⟨a, b⟩
    simp only [Dinf, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    cases a <;> cases b <;> decide
  have hDiF : Dinf ∩ {ω | δprod 0 ω = false} = {(false, true)} := by
    rw [hF]
    ext ⟨a, b⟩
    simp only [Dinf, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Prod.mk.injEq]
    cases a <;> cases b <;> decide
  have hDiT : Dinf ∩ {ω | δprod 0 ω = true} = {ω | ω.1 = true} := by
    rw [hT]
    ext ω
    simp only [Dinf, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h1⟩
      exact h1
    · intro h1
      exact ⟨Or.inl h1, h1⟩
  have hδ : ∀ p, Measurable (δprod p) := fun p => measurable_fst
  have hindep : iIndepFun δprod Pprod := iIndepFun.of_subsingleton
  have hlaw : ∀ p, HasLaw (δprod p) (bernoulliMeasure true false qThird) Pprod :=
    fun p => MeasurePreserving.hasLaw measurePreserving_fst
  have hsing : MeasurableSet ({(false, false)} : Set (Bool × Bool)) := by
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton false).prod (measurableSet_singleton false)
  have hreal_sing : Pprod.real {(false, false)} = 1 / 3 := by
    rw [← Set.singleton_prod_singleton, hsingF, measureReal_prod_prod, hP1F, hP2F]
    norm_num
  have hreal_univ : Pprod.real Set.univ = 1 := by simp [measureReal_def]
  have htD : (Pprod Dinf).toReal = 2 / 3 := by
    rw [← measureReal_def, hD_eq, measureReal_compl hsing, hreal_univ, hreal_sing]
    norm_num
  have htDiF : (Pprod (Dinf ∩ {ω | δprod 0 ω = false})).toReal = 1 / 3 := by
    rw [← measureReal_def, hDiF, ← Set.singleton_prod_singleton, hsingF, hsingT,
      measureReal_prod_prod, hP1F, hP2T]
    norm_num
  have htDiT : (Pprod (Dinf ∩ {ω | δprod 0 ω = true})).toReal = 1 / 3 := by
    rw [← measureReal_def, hDiT, ← hT]
    exact ((hlaw 0).measureReal_eq (p := fun x : Bool => x = true) hTb).trans hP1T
  have hD : MeasurableSet Dinf := by
    have h1 : MeasurableSet {ω : Bool × Bool | ω.1 = true} :=
      measurable_fst (measurableSet_singleton true)
    have h2 : MeasurableSet {ω : Bool × Bool | ω.2 = true} :=
      measurable_snd (measurableSet_singleton true)
    exact h1.union h2
  have hcondF : (cond Pprod Dinf).real {ω | δprod 0 ω = false} = 1 / 2 := by
    rw [measureReal_def, cond_apply hD, ENNReal.toReal_mul, ENNReal.toReal_inv, htD, htDiF]
    norm_num
  have hcondT : (cond Pprod Dinf).real {ω | δprod 0 ω = true} = 1 / 2 := by
    rw [measureReal_def, cond_apply hD, ENNReal.toReal_mul, ENNReal.toReal_inv, htD, htDiT]
    norm_num
  have hq0 : (0 : ℝ) < (qThird : ℝ) := by rw [qThird_coe]; norm_num
  have hq1 : (qThird : ℝ) < 1 := by rw [qThird_coe]; norm_num
  have hDpos : Pprod Dinf ≠ 0 := by
    intro hcon
    rw [hcon, ENNReal.toReal_zero] at htD
    norm_num at htD
  have hpos : 0 < (cond Pprod Dinf).real {ω | δprod 0 ω = false} := by
    rw [hcondF]
    norm_num
  have h := (glm_parameterization_properties.{0, 0, _} (1 : ℝ) (by norm_num) βex xex).2.2
    Pprod δprod qThird Dinf hδ hindep hlaw hq0 hq1 hD hDpos 0 hpos
  refine ⟨?_, ?_⟩
  · rw [h, hcondT, hcondF, qThird_odds]
    norm_num
  · rw [hcondT, hcondF]
    norm_num

end DomainsTest.Biology.GLMPhylogeographicDiffusion
