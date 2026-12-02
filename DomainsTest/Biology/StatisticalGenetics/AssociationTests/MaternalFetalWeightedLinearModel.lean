/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.MaternalFetalWeightedLinearModel
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open Domains.Biology.StatisticalGenetics.MaternalFetal
open scoped ENNReal

private theorem uniform_integral {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ((PMF.uniformFintype α).toMeasure)[f] = (Fintype.card α : ℝ)⁻¹ * ∑ x, f x := by
  rw [PMF.integral_eq_sum, Finset.mul_sum]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

private abbrev Gametes := (Bool × Bool) × Bool
private noncomputable def μ : Measure Gametes := (PMF.uniformFintype Gametes).toMeasure

private def gf (x : Gametes) : ℝ := (x.1.1.toNat : ℝ) + x.2.toNat
private def gm (x : Gametes) : ℝ := (x.1.1.toNat : ℝ) + x.1.2.toNat
private def y (x : Gametes) : ℝ := 2 * gf x + 3 * gm x

-- Enumerate the eight equally likely triples. Only the shared maternal allele contributes
-- to the covariance. This calculation does not invoke the weighted linear model theorem.
example : Var[gf; μ] = 1 / 2 ∧ Var[gm; μ] = 1 / 2 ∧ cov[gf, gm; μ] = 1 / 4 := by
  change _ ∧ _ ∧ cov[gf, gm; (PMF.uniformFintype Gametes).toMeasure] = _
  have hf : MemLp gf 2 (PMF.uniformFintype Gametes).toMeasure := MemLp.of_discrete
  have hm : MemLp gm 2 (PMF.uniformFintype Gametes).toMeasure := MemLp.of_discrete
  dsimp only [μ]
  rw [variance_eq_sub hf, variance_eq_sub hm, covariance_eq_sub hf hm]
  simp only [Pi.pow_apply, Pi.mul_apply, uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Gametes, gf, gm, Bool.toNat]

-- With effects (2, 3) and no error, direct enumeration gives the two squared-loss quadratics.
-- Their minimizing intercept/slope pairs are (3/2, 7/2) and (1, 4), respectively.
example (a b : ℝ) :
    (∫ x, (y x - a - b * gf x) ^ 2 ∂μ) = 27 / 8 + (a + b - 5) ^ 2 + (b - 7 / 2) ^ 2 / 2 ∧
    (∫ x, (y x - a - b * gm x) ^ 2 ∂μ) = 3 / 2 + (a + b - 5) ^ 2 + (b - 4) ^ 2 / 2 := by
  simp only [μ, uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool]
  constructor <;> norm_num [Gametes, y, gf, gm, Bool.toNat] <;> ring

example : (4 / 3 : ℝ) * (7 / 2) - (2 / 3) * 4 = 2 ∧
    (4 / 3 : ℝ) * 4 - (2 / 3) * (7 / 2) = 3 := by
  norm_num

-- At a constant dosage of 2 the line's slope can be arbitrary: the intercept absorbs it.
example (b : ℝ) :
    IsMinOn (fun q : ℝ × ℝ ↦ ∫ _ : Unit, (5 - q.1 - q.2 * (2 : ℝ)) ^ 2 ∂(Measure.dirac ()))
      Set.univ (5 - 2 * b, b) := by
  rw [isMinOn_univ_iff]
  intro q
  simp only [integral_const, probReal_univ, one_smul]
  have hz : (5 : ℝ) - (5 - 2 * b) - b * 2 = 0 := by ring
  rw [hz]
  simpa using sq_nonneg (5 - q.1 - q.2 * 2)

private def sign (b : Bool) : ℝ := if b then 1 else -1
private noncomputable abbrev ν : Measure (Bool × Bool) := (PMF.uniformFintype (Bool × Bool)).toMeasure

-- Independent estimates: the four adjusted values are (0, ±8/3, 0) for the fetal correction
-- and (±2, ±10/3) for the maternal correction, with all four outcomes equally likely.
example : Var[fun x ↦ (4 / 3) * sign x.1 - (2 / 3) * (2 * sign x.2); ν] = 32 / 9 ∧
    Var[fun x ↦ (4 / 3) * (2 * sign x.2) - (2 / 3) * sign x.1; ν] = 68 / 9 := by
  dsimp only [ν]
  rw [variance_eq_sub MemLp.of_discrete, variance_eq_sub MemLp.of_discrete]
  simp only [Pi.pow_apply, uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [sign]

-- Perfect overlap: taking (Bf, Bm) = (U, 2U) gives adjusted values 0 and 2U, not the
-- variances above. This detects an omitted covariance term or an incorrect sign or factor.
example : Var[fun x ↦ (4 / 3) * sign x.1 - (2 / 3) * (2 * sign x.1); ν] = 0 ∧
    Var[fun x ↦ (4 / 3) * (2 * sign x.1) - (2 / 3) * sign x.1; ν] = 4 := by
  dsimp only [ν]
  rw [variance_eq_sub MemLp.of_discrete, variance_eq_sub MemLp.of_discrete]
  simp only [Pi.pow_apply, uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [sign]

-- A mother homozygous for `true` passes `true` with certainty. At allele frequency 1/2,
-- such a mother has probability 1/4 and the father passes `false` with probability 1/2.
-- Test both orderings of these two fetal alleles against the actual PMF.
example :
    let G := iidGenotype (PMF.uniformFintype Bool)
    maternalFetalGenotypeLaw G ((true, true), (true, false)) = 1 / 8 ∧
      maternalFetalGenotypeLaw G ((true, true), (false, true)) = 0 := by
  dsimp only
  constructor
  · apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (ENNReal.div_ne_top (by norm_num) (by norm_num))).1
    rw [maternalFetalGenotypeLaw_apply]
    norm_num [gamete_iidGenotype, transmit_apply, PMF.uniformFintype_apply, ENNReal.toReal_add,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]
  · simp [maternalFetalGenotypeLaw_apply, transmit_apply]

-- Public API client on the canonical joint-law probability space. It uses the law as an
-- opaque distribution, and checks the concrete allele frequency and covariance.
example :
    let G := iidGenotype (PMF.uniformFintype Bool)
    let m := (maternalFetalGenotypeLaw G).toMeasure
    cov[fun z ↦ (z.2.1.toNat : ℝ) + z.2.2.toNat,
      fun z ↦ (z.1.1.toNat : ℝ) + z.1.2.toNat; m] = 1 / 4 := by
  dsimp only
  let G := iidGenotype (PMF.uniformFintype Bool)
  let m := (maternalFetalGenotypeLaw G).toMeasure
  have hLaw : HasLaw (fun z : (Bool × Bool) × (Bool × Bool) ↦ (z.1, z.2)) m m :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hp : (gamete G true).toReal = 1 / 2 := by
    dsimp only [G]
    rw [gamete_iidGenotype]
    norm_num [PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have h := (maternal_fetal_weighted_linear_model.1 hLaw (memLp_const 0) 2 3).2.2.1
  rw [hp] at h
  convert h using 1
  norm_num

-- The sampling-variance clause does not require access to the phenotype or genotype space.
example : Var[fun x ↦ (4 / 3) * (2 * sign x.1) - (2 / 3) * sign x.1; ν] = 4 := by
  let Bf : Bool × Bool → ℝ := fun x ↦ sign x.1
  let Bm : Bool × Bool → ℝ := fun x ↦ 2 * sign x.1
  have hf : MemLp Bf 2 ν := MemLp.of_discrete
  have hm : MemLp Bm 2 ν := MemLp.of_discrete
  have h := (maternal_fetal_weighted_linear_model.2 Bf Bm hf hm).2.1
  have hVf : Var[Bf; ν] = 1 := by
    rw [variance_eq_sub hf]
    simp only [ν, Bf, Pi.pow_apply, uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [sign]
  have hVm : Var[Bm; ν] = 4 := by
    change variance (fun x : Bool × Bool ↦ 2 * Bf x) ν = 4
    rw [variance_const_mul, hVf]
    norm_num
  have hC : cov[Bf, Bm; ν] = 2 := by
    change cov[Bf, fun x ↦ 2 * Bf x; ν] = 2
    rw [covariance_const_mul_right, covariance_self hf.aemeasurable, hVf, mul_one]
  rw [hVf, hVm, hC] at h
  convert h using 1
  norm_num
