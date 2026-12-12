/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.NeutralQuantitativeDifferentiation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open Domains.Biology.PopulationGenetics.WrightFStatistics

namespace DomainsTest.Biology.PopulationGenetics.NeutralQuantitativeDifferentiation

noncomputable section

private abbrev Population := Fin 2 → Bool
private abbrev Genotype := Fin 2 → Bool × Bool

private def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
private def coin := bernoulliMeasure true false half

private instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

private def popLaw : Measure Population := Measure.pi fun _ ↦ coin

private instance : IsProbabilityMeasure popLaw := by
  unfold popLaw coin
  infer_instance

private def p (i : Fin 2) (ω : Population) : ℝ := if ω i then 3 / 4 else 1 / 4
private def a (i : Fin 2) : ℝ := if i = 0 then 1 else -2

private lemma hp (i : Fin 2) (ω : Population) : p i ω ∈ Set.Icc 0 1 := by
  cases h : ω i <;> simp only [p, h, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> norm_num

private def locus (ω : Population) (i : Fin 2) : Measure (Bool × Bool) :=
  (iidGenotype (bernoulliMeasure true false ⟨p i ω, hp i ω⟩).toPMF).toMeasure

private instance (ω : Population) (i : Fin 2) : IsProbabilityMeasure (locus ω i) := by
  unfold locus
  infer_instance

private def trait (a : Fin 2 → ℝ) (x : Genotype) : ℝ :=
  (∑ i, ((if (x i).1 then a i else 0) + (if (x i).2 then a i else 0))) + 3

private def between (a : Fin 2 → ℝ) : ℝ :=
  variance (fun ω ↦ ∫ x, trait a x ∂Measure.pi (locus ω)) popLaw

private def within (a : Fin 2 → ℝ) : ℝ :=
  ∫ ω, variance (trait a) (Measure.pi (locus ω)) ∂popLaw

private def scale (a : Fin 2 → ℝ) : ℝ := ∑ i, 4 * (a i) ^ 2 * (1 / 2 : ℝ) * (1 - 1 / 2)

private lemma bernoulli_mass (q : Set.Icc (0 : ℝ) 1) (x : Bool) :
    (bernoulliMeasure true false q).real {x} = if x then (q : ℝ) else 1 - (q : ℝ) := by
  cases x
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)

private lemma genotype_mass (q : Set.Icc (0 : ℝ) 1) (x y : Bool) :
    (iidGenotype (bernoulliMeasure true false q).toPMF).toMeasure.real {(x, y)} =
      (if x then (q : ℝ) else 1 - q) * (if y then (q : ℝ) else 1 - q) := by
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    iidGenotype_apply, ENNReal.toReal_mul, Measure.toPMF_apply]
  exact congrArg₂ (· * ·) (bernoulli_mass q x) (bernoulli_mass q y)

private lemma locus_mass (ω : Population) (i : Fin 2) (x y : Bool) :
    (locus ω i).real {(x, y)} = (if x then p i ω else 1 - p i ω) *
      (if y then p i ω else 1 - p i ω) :=
  genotype_mass ⟨p i ω, hp i ω⟩ x y

-- Enumerate the two coordinates of a product law, rather than using variance additivity.
private lemma integral_two {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ν : Fin 2 → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (f : (Fin 2 → α) → ℝ) :
    ∫ x, f x ∂Measure.pi ν = ∑ x, ∑ y, ((ν 0).real {x} * (ν 1).real {y}) * f ![x, y] := by
  rw [integral_fintype .of_finite]
  rw [← (finTwoArrowEquiv α).symm.sum_comp (fun x ↦ (Measure.pi ν).real {x} • f x),
    Fintype.sum_prod_type]
  simp [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul,
    finTwoArrowEquiv, smul_eq_mul]

private lemma fair_mass (x : Bool) : coin.real {x} = 1 / 2 := by
  cases x <;> norm_num [coin, bernoulli_mass, half]

private lemma pop_integral (f : Population → ℝ) :
    (∫ ω, f ω ∂popLaw) =
      (f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true]) / 4 := by
  rw [popLaw, integral_two]
  simp only [fair_mass, Fintype.sum_bool]
  ring

-- The four population means are 5/2, 1/2, 7/2 and 3/2 (overall mean 2).
-- Enumerating all 16 ordered genotypes also gives their second moments directly.
private lemma pop_mean (x y : Bool) : (∫ g, trait a g ∂Measure.pi (locus ![x, y])) =
    (if x then 3 / 2 else 1 / 2) - (if y then 3 else 1) + 3 := by
  rw [integral_two]
  cases x <;> cases y <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, locus_mass, trait, Fin.sum_univ_two, p, a]

private lemma pop_variance (x y : Bool) :
    variance (trait a) (Measure.pi (locus ![x, y])) = 15 / 8 := by
  rw [variance_eq_sub .of_discrete, pop_mean, integral_two]
  cases x <;> cases y <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, locus_mass, trait, Fin.sum_univ_two, p, a]

private lemma between_value : between a = 5 / 4 := by
  rw [between, variance_eq_sub .of_discrete, pop_integral, pop_integral]
  simp only [Pi.pow_apply, pop_mean]
  norm_num

private lemma within_value : within a = 15 / 8 := by
  rw [within, pop_integral]
  norm_num [pop_variance]

-- Independently check both identities, the total and the ratio with mixed-sign effects.
example : scale a = 5 ∧ between a = (1 / 4) * scale a ∧
    2 * within a = (1 - 1 / 4) * scale a ∧ between a + 2 * within a = scale a ∧
    (if between a + 2 * within a = 0 then none else
      some (between a / (between a + 2 * within a))) = some (1 / 4) := by
  norm_num [between_value, within_value, scale, a, Fin.sum_univ_two]

-- With zero effects the score is constant even though both loci are polymorphic.
example : scale 0 = 0 ∧ between 0 = 0 ∧ within 0 = 0 ∧
    (if between 0 + 2 * within 0 = 0 then none else
      some (between 0 / (between 0 + 2 * within 0))) = none := by
  have hflat : trait 0 = fun _ ↦ 3 := by
    funext x
    simp [trait]
  have hz {X : Type} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ] :
      variance (fun _ ↦ 3) ρ = 0 := by
    rw [variance_eq_integral aemeasurable_const]
    simp
  simp [scale, between, within, hflat, hz popLaw, fun ω ↦ hz (Measure.pi (locus ω))]

-- Client: the two independent fair coins have frequency means 1/2 and variances 1/16.
example :
    (if between a + 2 * within a = 0 then none else
      some (between a / (between a + 2 * within a))) = some (1 / 4) ∧
    (if between 0 + 2 * within 0 = 0 then none else
      some (between 0 / (between 0 + 2 * within 0))) = none := by
  have hmean (i : Fin 2) : (∫ ω, p i ω ∂popLaw) = 1 / 2 := by
    fin_cases i <;> norm_num [pop_integral, p]
  have hvar (i : Fin 2) : variance (p i) popLaw = (1 / 4) * (1 / 2) * (1 - 1 / 2) := by
    rw [variance_eq_sub .of_discrete, hmean, pop_integral]
    fin_cases i <;> norm_num [p]
  have hindep : iIndepFun p popLaw :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ coin)
      (X := fun _ b ↦ if b then (3 / 4 : ℝ) else 1 / 4) fun _ ↦ .of_discrete
  have h (effects : Fin 2 → ℝ) :=
    qst_eq_fst_of_neutral_additive effects (fun _ ↦ 1 / 2) 3 p hp
      (fun _ ↦ measurable_of_finite _) hindep (F := 1 / 4) (by constructor <;> norm_num) hmean hvar
  refine ⟨(h a).2.2.2.2.1 ?_, ((h 0).2.2.2.2.2 ?_).2.2⟩
  · change 0 < scale a
    norm_num [scale, a, Fin.sum_univ_two]
  · change scale 0 = 0
    simp [scale]

-- At zero drift both loci remain at frequency 1/2, with the same nonzero effects.
private def noDriftLaw : Measure Genotype :=
  Measure.pi fun _ ↦ (iidGenotype (bernoulliMeasure true false half).toPMF).toMeasure

private instance : IsProbabilityMeasure noDriftLaw := by
  unfold noDriftLaw
  infer_instance

private def noDriftBetween : ℝ :=
  variance (fun _ : Population ↦ ∫ g, trait a g ∂noDriftLaw) popLaw

private def noDriftWithin : ℝ :=
  ∫ _ : Population, variance (trait a) noDriftLaw ∂popLaw

-- Enumerating the 16 equally likely genotypes gives first and second moments 2 and 13/2.
example : noDriftBetween = 0 ∧ noDriftWithin = 5 / 2 ∧
    (if noDriftBetween + 2 * noDriftWithin = 0 then none else
      some (noDriftBetween / (noDriftBetween + 2 * noDriftWithin))) = some 0 := by
  have he : (∫ g, trait a g ∂noDriftLaw) = 2 := by
    rw [noDriftLaw, integral_two]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, genotype_mass, half, trait, Fin.sum_univ_two, a]
  have he₂ : (∫ g, trait a g ^ 2 ∂noDriftLaw) = 13 / 2 := by
    rw [noDriftLaw, integral_two]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, genotype_mass, half, trait, Fin.sum_univ_two, a]
  have hb : noDriftBetween = 0 := by
    rw [noDriftBetween, he, variance_eq_integral aemeasurable_const]
    simp
  have hw : noDriftWithin = 5 / 2 := by
    rw [noDriftWithin, integral_const, variance_eq_sub .of_discrete, he]
    simp only [Pi.pow_apply]
    rw [he₂]
    norm_num
  norm_num [hb, hw]

-- Applying the theorem must return a defined ratio even though V_B vanishes.
example : (if noDriftBetween + 2 * noDriftWithin = 0 then none else
    some (noDriftBetween / (noDriftBetween + 2 * noDriftWithin))) = some 0 := by
  let q : Fin 2 → Population → ℝ := fun _ _ ↦ 1 / 2
  have hq (i : Fin 2) (ω : Population) : q i ω ∈ Set.Icc 0 1 := half.property
  have hindep : iIndepFun q popLaw :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ coin) (X := fun _ _ ↦ (1 / 2 : ℝ))
      fun _ ↦ aemeasurable_const
  have hm (i : Fin 2) : (∫ ω, q i ω ∂popLaw) = 1 / 2 := by simp [q]
  have hv (i : Fin 2) : variance (q i) popLaw = 0 * (1 / 2) * (1 - 1 / 2) := by
    change variance (fun _ : Population ↦ 1 / 2) popLaw = _
    rw [variance_eq_integral aemeasurable_const]
    simp
  have h := qst_eq_fst_of_neutral_additive a (fun _ ↦ 1 / 2) 3 q hq
    (fun _ ↦ measurable_const) hindep (F := 0) (by constructor <;> norm_num) hm hv
  apply h.2.2.2.2.1
  change 0 < scale a
  norm_num [scale, a, Fin.sum_univ_two]

end

end DomainsTest.Biology.PopulationGenetics.NeutralQuantitativeDifferentiation
