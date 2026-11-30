/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Probability.HasLaw
public import MathlibExt.Probability.Statistics.LinearModel.PopulationLeastSquares

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted linear model for maternal and fetal genetic effects

For one biallelic autosomal locus under random mating and Hardy–Weinberg proportions,
the maternal and fetal allele counts have equal variance and covariance equal to half that
variance. For a linear trait with a square-integrable error uncorrelated with both counts,
this gives the two population marginal slopes when the variance is positive. Inverting the
mixing of maternal and fetal effects gives the weighted linear model correction. For any two
square-integrable marginal estimates the variance of each correction includes their covariance;
the covariance term vanishes for independent estimates.

## References

* Nicole M Warrington, Robin N Beaumont, Momoko Horikoshi et al.,
  *Maternal and fetal genetic effects on birth weight and their relevance to cardio-metabolic
  risk factors*, Nature Genetics 51 (2019), 804–814, Methods,
  “Approximation of the SEM for genome-wide analyses” (the two WLM-adjusted effect equations),
  <https://doi.org/10.1038/s41588-019-0403-1>.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open MathlibExt.Probability.Statistics.LinearModel
open scoped ENNReal

universe u

namespace Domains.Biology.StatisticalGenetics

/-- **Joint maternal and fetal genotype law.** For a biallelic parental genotype law `G`, draw
an ordered maternal genotype at the Hardy–Weinberg proportions of `gamete G`. Draw a maternal
transmission from this genotype by fair segregation and a paternal allele independently from
`gamete G`. Return the maternal genotype and the ordered fetal genotype (transmitted maternal
allele first). -/
noncomputable def maternalFetalGenotypeLaw (G : PMF (Bool × Bool)) :
    PMF ((Bool × Bool) × (Bool × Bool)) :=
  (offspring G).bind fun m ↦ (transmit m).bind fun t ↦ (gamete G).map fun p ↦ (m, (t, p))

local notation "dosage" =>
  (fun g : Bool × Bool ↦ (Bool.toNat (Prod.fst g) : ℝ) + (Bool.toNat (Prod.snd g) : ℝ))

private theorem joint_mass (G : PMF (Bool × Bool)) (a b t d : Bool) :
    maternalFetalGenotypeLaw G ((a, b), (t, d)) =
      gamete G a * gamete G b * transmit (a, b) t * gamete G d := by
  cases a <;> cases b <;> cases t <;> cases d <;>
    simp [maternalFetalGenotypeLaw, PMF.bind_apply, PMF.map_apply, tsum_fintype,
      offspring_apply, mul_assoc]

private theorem transmit_toReal (a b t : Bool) :
    (transmit (a, b) t).toReal = (if a = t then (1 : ℝ) / 2 else 0) +
      (if b = t then (1 : ℝ) / 2 else 0) := by
  cases a <;> cases b <;> cases t <;>
    norm_num [transmit_apply, ENNReal.toReal_add, ENNReal.toReal_inv]

private theorem genotype_moments (G : PMF (Bool × Bool)) :
    let ν := (maternalFetalGenotypeLaw G).toMeasure
    let p := (gamete G true).toReal
    let v := 2 * p * (1 - p)
    Var[fun z ↦ dosage z.2; ν] = v ∧ Var[fun z ↦ dosage z.1; ν] = v ∧
      cov[fun z ↦ dosage z.2, fun z ↦ dosage z.1; ν] = v / 2 := by
  dsimp only
  set ν := (maternalFetalGenotypeLaw G).toMeasure
  set p := (gamete G true).toReal with hp
  have hq : (gamete G false).toReal = 1 - p := by
    rw [hp]
    linarith only [freq_true_add_freq_false G]
  have hexpect (f : (Bool × Bool) × (Bool × Bool) → ℝ) :
      ν[f] = ∑ a : Bool, ∑ b : Bool, ∑ t : Bool, ∑ d : Bool,
        (gamete G a).toReal * (gamete G b).toReal * (transmit (a, b) t).toReal *
          (gamete G d).toReal * f ((a, b), (t, d)) := by
    dsimp only [ν]
    rw [PMF.integral_eq_sum]
    simp only [Fintype.sum_prod_type, joint_mass, ENNReal.toReal_mul, smul_eq_mul]
  have hmf : ν[fun z ↦ dosage z.2] = 2 * p := by
    rw [hexpect]
    norm_num [Fintype.sum_bool, transmit_toReal, Bool.toNat, hq, ← hp]
    ring
  have hmm : ν[fun z ↦ dosage z.1] = 2 * p := by
    rw [hexpect]
    norm_num [Fintype.sum_bool, transmit_toReal, Bool.toNat, hq, ← hp]
    ring
  have hsf : ν[fun z ↦ dosage z.2 ^ 2] = 2 * p + 2 * p ^ 2 := by
    rw [hexpect]
    norm_num [Fintype.sum_bool, transmit_toReal, Bool.toNat, hq, ← hp]
    ring
  have hsm : ν[fun z ↦ dosage z.1 ^ 2] = 2 * p + 2 * p ^ 2 := by
    rw [hexpect]
    norm_num [Fintype.sum_bool, transmit_toReal, Bool.toNat, hq, ← hp]
    ring
  have hfm : ν[fun z ↦ dosage z.2 * dosage z.1] = p + 3 * p ^ 2 := by
    rw [hexpect]
    norm_num [Fintype.sum_bool, transmit_toReal, Bool.toNat, hq, ← hp]
    ring
  have hf : MemLp (fun z ↦ dosage z.2) 2 ν := MemLp.of_discrete
  have hm : MemLp (fun z ↦ dosage z.1) 2 ν := MemLp.of_discrete
  rw [variance_eq_sub hf, variance_eq_sub hm, covariance_eq_sub hf hm]
  simp only [Pi.pow_apply, Pi.mul_apply, hmf, hmm, hsf, hsm, hfm]
  constructor <;> [skip; constructor] <;> ring

private theorem marginal_fit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y X : Ω → ℝ} (hY : MemLp Y 2 μ) (hX : MemLp X 2 μ)
    {s : ℝ} (hCov : cov[Y, X; μ] = s * Var[X; μ]) (a b : ℝ) :
    IsMinOn (fun q : ℝ × ℝ ↦ ∫ ω, (Y ω - q.1 - q.2 * X ω) ^ 2 ∂μ) Set.univ (a, b) ↔
      (Var[X; μ] = 0 ∨ b = s) ∧ a = μ[Y] - b * μ[X] := by
  by_cases hv : Var[X; μ] = 0
  · have hconst := ae_eq_integral_of_variance_eq_zero hX hv
    have hloss (q : ℝ × ℝ) : (∫ ω, (Y ω - q.1 - q.2 * X ω) ^ 2 ∂μ) =
        Var[Y; μ] + (μ[Y] - (q.1 + q.2 * μ[X])) ^ 2 := by
      let c := q.1 + q.2 * μ[X]
      have heq : (∫ ω, (Y ω - q.1 - q.2 * X ω) ^ 2 ∂μ) = ∫ ω, (Y ω - c) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hconst] with ω hω
        rw [hω]
        dsimp only [c]
        ring
      have hshift : MemLp (fun ω ↦ Y ω - c) 2 μ := hY.sub (memLp_const c)
      have h := variance_eq_sub hshift
      simp only [Pi.pow_apply] at h
      rw [variance_sub_const hY.aestronglyMeasurable,
        integral_sub (hY.integrable one_le_two) (integrable_const c), integral_const] at h
      rw [heq]
      simpa only [probReal_univ, one_smul] using (eq_sub_iff_add_eq.mp h).symm
    simp only [hv, true_or, true_and, isMinOn_univ_iff]
    constructor
    · intro h
      have h' := h (μ[Y], 0)
      rw [hloss (a, b), hloss (μ[Y], 0)] at h'
      simp only [zero_mul, add_zero, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h'
      have hz : μ[Y] - (a + b * μ[X]) = 0 := by
        nlinarith only [h', sq_nonneg (μ[Y] - (a + b * μ[X]))]
      linarith only [hz]
    · intro h q
      rw [hloss (a, b), hloss q]
      have hz : μ[Y] - (a + b * μ[X]) = 0 := by linarith only [h]
      simp [hz, sq_nonneg]
  · have hpos := lt_of_le_of_ne (variance_nonneg X μ) (Ne.symm hv)
    rw [isMinOn_population_least_squares_iff hY hX hpos, hCov, mul_div_cancel_right₀ _ hv]
    simp [hv]

private theorem adjusted_variance {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {B C : Ξ → ℝ} (hB : MemLp B 2 ν) (hC : MemLp C 2 ν) :
    Var[fun ω ↦ (4 / 3) * B ω - (2 / 3) * C ω; ν] =
      (16 / 9) * Var[B; ν] + (4 / 9) * Var[C; ν] - (16 / 9) * cov[B, C; ν] := by
  rw [variance_fun_sub (hB.const_mul (4 / 3)) (hC.const_mul (2 / 3)),
    variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- **Weighted linear model for maternal and fetal genetic effects.** Let `mother` and `own` be
ordered biallelic genotypes on a probability space, with joint law `maternalFetalGenotypeLaw G`
(Hardy–Weinberg maternal proportions, fair segregation, and independent paternal transmission).
The counts of `true` alleles `Gm` and `Gf` both have variance `v = 2p(1-p)`, where `p` is the
frequency of `true`, and their covariance is `v/2`. For the linear trait
`Y = βf * Gf + βm * Gm + e`, suppose `e` is square-integrable and uncorrelated with each count.
The two population least-squares fits with an intercept have slopes `βf + βm/2` and `βm + βf/2`
when `v > 0`. At `v = 0` every slope minimizes the loss with the corresponding intercept
`E[Y] - slope * E[count]`, so the slopes are not identifiable. The inverse slope transformation
recovers `βf` and `βm` by taking `4/3` times the corresponding marginal slope minus `2/3` times
the other one.

For any square-integrable marginal estimates `Bf` and `Bm` on a probability space (possibly
different from the population space), the same transformation has adjusted fetal variance
`(16/9) Var(Bf) + (4/9) Var(Bm) - (16/9) Cov(Bf, Bm)`, and the maternal variance exchanges the
two marginal variances. If the estimates are independent, as for separate independent samples,
the covariance term is absent in both formulas. No independence is required for the first pair
of variance formulas. See Warrington, Beaumont, Horikoshi et al. (2019), Methods,
“Approximation of the SEM for genome-wide analyses”, the two WLM-adjusted effect equations. -/
theorem maternal_fetal_weighted_linear_model :
    (∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {G : PMF (Bool × Bool)} {mother own : Ω → Bool × Bool},
      HasLaw (fun ω ↦ (mother ω, own ω)) (maternalFetalGenotypeLaw G).toMeasure μ →
      ∀ {e : Ω → ℝ}, MemLp e 2 μ → ∀ βf βm : ℝ,
      let Gf := fun ω ↦ dosage (own ω)
      let Gm := fun ω ↦ dosage (mother ω)
      let Y := fun ω ↦ βf * Gf ω + βm * Gm ω + e ω
      let p := (gamete G true).toReal
      let v := 2 * p * (1 - p)
      Var[Gf; μ] = v ∧ Var[Gm; μ] = v ∧ cov[Gf, Gm; μ] = v / 2 ∧
        (cov[e, Gf; μ] = 0 → cov[e, Gm; μ] = 0 →
          (∀ a b : ℝ, IsMinOn (fun q : ℝ × ℝ ↦ ∫ ω, (Y ω - q.1 - q.2 * Gf ω) ^ 2 ∂μ)
              Set.univ (a, b) ↔ (v = 0 ∨ b = βf + βm / 2) ∧ a = μ[Y] - b * μ[Gf]) ∧
          (∀ a b : ℝ, IsMinOn (fun q : ℝ × ℝ ↦ ∫ ω, (Y ω - q.1 - q.2 * Gm ω) ^ 2 ∂μ)
              Set.univ (a, b) ↔ (v = 0 ∨ b = βm + βf / 2) ∧ a = μ[Y] - b * μ[Gm]) ∧
          (∀ bf bm : ℝ, (bf = βf + βm / 2 ∧ bm = βm + βf / 2) ↔
            (4 / 3) * bf - (2 / 3) * bm = βf ∧ (4 / 3) * bm - (2 / 3) * bf = βm))) ∧
    (∀ {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
      (Bf Bm : Ξ → ℝ), MemLp Bf 2 ν → MemLp Bm 2 ν →
      let Af := fun ω ↦ (4 / 3) * Bf ω - (2 / 3) * Bm ω
      let Am := fun ω ↦ (4 / 3) * Bm ω - (2 / 3) * Bf ω
      let Vf := (16 / 9) * Var[Bf; ν] + (4 / 9) * Var[Bm; ν]
      let Vm := (16 / 9) * Var[Bm; ν] + (4 / 9) * Var[Bf; ν]
      Var[Af; ν] = Vf - (16 / 9) * cov[Bf, Bm; ν] ∧
      Var[Am; ν] = Vm - (16 / 9) * cov[Bf, Bm; ν] ∧
      (Bf ⟂ᵢ[ν] Bm → Var[Af; ν] = Vf ∧ Var[Am; ν] = Vm)) := by
  constructor
  · intro Ω _ μ _ G mother own hLaw e he βf βm
    dsimp only
    let Gf : Ω → ℝ := fun ω ↦ dosage (own ω)
    let Gm : Ω → ℝ := fun ω ↦ dosage (mother ω)
    let ν := (maternalFetalGenotypeLaw G).toMeasure
    let p := (gamete G true).toReal
    let v := 2 * p * (1 - p)
    have hfd : MemLp (fun z ↦ dosage z.2) 2 ν := MemLp.of_discrete
    have hmd : MemLp (fun z ↦ dosage z.1) 2 ν := MemLp.of_discrete
    have hf : MemLp Gf 2 μ := hLaw.memLp_fun_comp hfd
    have hm : MemLp Gm 2 μ := hLaw.memLp_fun_comp hmd
    obtain ⟨hvf, hvm, hcov⟩ := genotype_moments G
    have hf' : Var[Gf; μ] = v := by
      rw [← covariance_self hf.aemeasurable, hLaw.covariance_fun_comp hfd.aemeasurable
        hfd.aemeasurable, covariance_self hfd.aemeasurable, hvf]
    have hm' : Var[Gm; μ] = v := by
      rw [← covariance_self hm.aemeasurable, hLaw.covariance_fun_comp hmd.aemeasurable
        hmd.aemeasurable, covariance_self hmd.aemeasurable, hvm]
    have hcov' : cov[Gf, Gm; μ] = v / 2 :=
      (hLaw.covariance_fun_comp hfd.aemeasurable hmd.aemeasurable).trans hcov
    refine ⟨hf', hm', hcov', fun hef hem ↦ ?_⟩
    let F := fun ω ↦ βf * Gf ω
    let M := fun ω ↦ βm * Gm ω
    have hF : MemLp F 2 μ := hf.const_mul βf
    have hM : MemLp M 2 μ := hm.const_mul βm
    have hy : MemLp (F + M + e) 2 μ := (hF.add hM).add he
    have hresponse {X : Ω → ℝ} (hx : MemLp X 2 μ) (hex : cov[e, X; μ] = 0) :
        cov[F + M + e, X; μ] = βf * cov[Gf, X; μ] + βm * cov[Gm, X; μ] := by
      rw [covariance_add_left (hF.add hM) he hx, covariance_add_left hF hM hx, hex, add_zero]
      dsimp only [F, M]
      rw [covariance_const_mul_left, covariance_const_mul_left]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun bf bm ↦ ?_⟩
    · change _ ↔ (v = 0 ∨ _) ∧ _
      rw [← hf']
      apply marginal_fit hy hf _ a b
      rw [hresponse hf hef, covariance_self hf.aemeasurable, covariance_comm Gm Gf, hcov', hf']
      ring
    · change _ ↔ (v = 0 ∨ _) ∧ _
      rw [← hm']
      apply marginal_fit hy hm _ a b
      rw [hresponse hm hem, hcov', covariance_self hm.aemeasurable, hm']
      ring
    · constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  · intro Ξ _ ν _ Bf Bm hBf hBm
    have hfvar := adjusted_variance hBf hBm
    have hmvar := adjusted_variance hBm hBf
    rw [covariance_comm Bm Bf] at hmvar
    refine ⟨hfvar, hmvar, fun hind ↦ ?_⟩
    simpa only [hind.covariance_eq_zero hBf hBm, mul_zero, sub_zero] using And.intro hfvar hmvar

end Domains.Biology.StatisticalGenetics
