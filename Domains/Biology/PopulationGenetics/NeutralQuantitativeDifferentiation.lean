/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

import Domains.Biology.StatisticalGenetics.CovarianceRelatives
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neutral additive trait differentiation

For a finite set of biallelic loci, a trait is a constant plus the sum of real per-copy effects.
Within a population the diploid genotypes have Hardy–Weinberg laws, independently across loci.
Over a probability space of populations, the measurable reference-allele frequencies are
independent and have ancestral means and variances given by a common drift coefficient
$F_{ST} \in [0,1)$. The between-population variance and twice the expected within-population
variance partition the ancestral scale in proportions $F_{ST}$ and $1-F_{ST}$. Their ratio
$Q_{ST}$ is the between-population variance divided by their sum. This is a ratio of population
moments, not the expectation of a sample ratio. It is undefined at zero total variance.

## References

* Noah A Rosenberg, Michael D Edge, Jonathan K Pritchard and Marcus W Feldman,
  *Interpreting polygenic scores, polygenic adaptation, and human phenotypic differences*,
  Evolution, Medicine, and Public Health 2019 (2019), 26–34, section
  “Polygenic adaptation: the null expectation” (https://doi.org/10.1093/emph/eoy036).
* Jeremy J. Berg and Graham Coop, *A Population Genetic Signal of Polygenic Adaptation*,
  PLOS Genetics 10 (2014), e1004412, “Estimating Genetic Values with GWAS Data,” equation (1),
  and “A Model of Genetic Value Drift,” equations (2)–(3) (https://doi.org/10.1371/journal.pgen.1004412).
  Here only the frequency moments are assumed, not a normal approximation or a model of covariance
  between sampled populations.
* For the single-locus additive and dominance decomposition, see
  `Domains.Biology.StatisticalGenetics.CovarianceRelatives` (`LocusModel.varG_eq`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg

open MathlibExt.Biology.StatisticalGenetics

namespace Domains.Biology.PopulationGenetics.WrightFStatistics

private lemma diploid_moments (q : Set.Icc (0 : ℝ) 1) (a : ℝ) :
    let ν := (iidGenotype (bernoulliMeasure true false q).toPMF).toMeasure
    let g : Bool × Bool → ℝ := fun x ↦ (if x.1 then a else 0) + (if x.2 then a else 0)
    (∫ x, g x ∂ν) = 2 * a * q ∧ variance g ν = 2 * a ^ 2 * q * (1 - q) := by
  let b := (bernoulliMeasure true false q).toPMF
  have htrue : (b true).toReal = (q : ℝ) := by
    change (bernoulliMeasure true false q).real {true} = _
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)
  have hfalse : (b false).toReal = 1 - (q : ℝ) := by
    change (bernoulliMeasure true false q).real {false} = _
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)
  -- Random mating preserves the law with independent copies of the same allele distribution.
  have heq : offspring (iidGenotype b) = iidGenotype b := by
    rw [offspring_eq_iidGenotype, gamete_iidGenotype]
  have hmass (x y : Bool) : (iidGenotype b (x, y)).toReal = (b x).toReal * (b y).toReal := by
    rw [← heq, offspring_apply, gamete_iidGenotype, ENNReal.toReal_mul]
  let m : MathlibExt.Biology.StatisticalGenetics.CovarianceRelatives.LocusModel Bool :=
    { p := fun x ↦ if x then (q : ℝ) else 1 - q
      p_nonneg := fun x ↦ by
        cases x
        · exact sub_nonneg.mpr q.property.2
        · exact q.property.1
      sum_p := by simp
      g := fun x y ↦ (if x then a else 0) + (if y then a else 0)
      g_symm := fun _ _ ↦ add_comm _ _ }
  have hfreq (x : Bool) : (b x).toReal = m.p x := by
    cases x
    · exact hfalse
    · exact htrue
  intro ν g
  have hsum (f : Bool × Bool → ℝ) :
      (∫ x, f x ∂ν) = ∑ x, ∑ y, m.p x * m.p y * f (x, y) := by
    change (∫ x, f x ∂(iidGenotype b).toMeasure) = _
    simp only [PMF.integral_eq_sum, Fintype.sum_prod_type, hmass, hfreq, smul_eq_mul]
  have hm : m.mean = 2 * a * q := by
    simp only [m, CovarianceRelatives.LocusModel.mean, Fintype.sum_bool,
      ite_true, Bool.false_eq_true, ite_false]
    ring
  have hmean : (∫ x, g x ∂ν) = m.mean := hsum g
  have hα (x : Bool) : m.alpha x = (if x then a else 0) - a * q := by
    rw [CovarianceRelatives.LocusModel.alpha, hm]
    cases x <;> simp only [m, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] <;> ring
  have hA : m.varA = 2 * a ^ 2 * q * (1 - q) := by
    simp only [CovarianceRelatives.LocusModel.varA, hα, Fintype.sum_bool, m,
      ite_true, Bool.false_eq_true, ite_false]
    ring
  have hδ (x y : Bool) : m.delta x y = 0 := by
    rw [CovarianceRelatives.LocusModel.delta, hm, hα, hα]
    change (if x then a else 0) + (if y then a else 0) - 2 * a * q -
      ((if x then a else 0) - a * q) - ((if y then a else 0) - a * q) = 0
    ring
  refine ⟨hmean.trans hm, ?_⟩
  rw [variance_eq_integral (measurable_of_finite g).aemeasurable, hmean, hsum]
  change m.varG = _
  rw [m.varG_eq, hA]
  simp [CovarianceRelatives.LocusModel.varD, hδ]

/-- **Neutral additive trait differentiation.** Let `ι` be a finite set of biallelic loci.
On the probability space of populations `μ`, the measurable reference-allele frequencies
`p i` take values in `[0,1]`, are independent across loci, have means `p₀ i`, and have variances
`F * p₀ i * (1 - p₀ i)` for a common drift coefficient `F ∈ [0,1)`. The within-population law
is the product over loci of Hardy–Weinberg diploid laws. The trait is a constant `c` plus `a i`
for each reference-allele copy at locus `i`, with no dominance or epistasis.

Writing `V_B` for the variance of the population mean, `V_W` for the mean within-population
(additive) variance, and `A = ∑ i, 4 * (a i)^2 * p₀ i * (1 - p₀ i)`, we have
`V_B = F * A`, `2 * V_W = (1 - F) * A`, and `V_B + 2 * V_W = A`. The scale `A` is positive
exactly when at least one locus with a nonzero effect segregates ancestrally. If `A > 0`, the
ratio `Q_ST = V_B / (V_B + 2 * V_W)` is `some F`; if `A = 0`, both variances vanish and the
ratio is undefined (`none`), including for an empty locus set.

See Rosenberg, Edge, Pritchard and Feldman (2019), “Polygenic adaptation: the null expectation”
(https://doi.org/10.1093/emph/eoy036), for the neutral-model comparison. -/
theorem qst_eq_fst_of_neutral_additive {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (a p₀ : ι → ℝ) (c : ℝ) (p : ι → Ω → ℝ)
    (hp : ∀ i ω, p i ω ∈ Set.Icc 0 1) (hp_meas : ∀ i, Measurable (p i))
    (hp_indep : iIndepFun p μ) {F : ℝ} (_hF : F ∈ Set.Ico 0 1)
    (hp_mean : ∀ i, (∫ ω, p i ω ∂μ) = p₀ i)
    (hp_var : ∀ i, variance (p i) μ = F * p₀ i * (1 - p₀ i)) :
    let ν := fun ω i ↦ (iidGenotype (bernoulliMeasure true false ⟨p i ω, hp i ω⟩).toPMF).toMeasure
    let g : ι → Bool × Bool → ℝ := fun i x ↦ (if x.1 then a i else 0) + (if x.2 then a i else 0)
    let trait : (ι → Bool × Bool) → ℝ := fun x ↦ (∑ i, g i (x i)) + c
    let V_B := variance (fun ω ↦ ∫ x, trait x ∂Measure.pi (ν ω)) μ
    let V_W := ∫ ω, variance trait (Measure.pi (ν ω)) ∂μ
    let A := ∑ i, 4 * (a i) ^ 2 * p₀ i * (1 - p₀ i)
    let Q_ST := if V_B + 2 * V_W = 0 then none else some (V_B / (V_B + 2 * V_W))
    V_B = F * A ∧ 2 * V_W = (1 - F) * A ∧ V_B + 2 * V_W = A ∧
      (0 < A ↔ ∃ i, a i ≠ 0 ∧ p₀ i ∈ Set.Ioo 0 1) ∧
      (0 < A → Q_ST = some F) ∧ (A = 0 → V_B = 0 ∧ V_W = 0 ∧ Q_ST = none) := by
  intro ν g trait V_B V_W A Q_ST
  have hm (ω : Ω) (i : ι) : MemLp (g i) 2 (ν ω i) :=
    .of_discrete
  have hmean (ω : Ω) :
      (∫ x, trait x ∂Measure.pi (ν ω)) = (∑ i, 2 * a i * p i ω) + c := by
    simp only [trait]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦
      integrable_comp_eval ((hm ω i).integrable one_le_two)) (integrable_const _),
      integral_finsetSum _ (fun i _ ↦ integrable_comp_eval ((hm ω i).integrable one_le_two))]
    simp only [integral_const, probReal_univ, one_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_comp_eval (hm ω i).aestronglyMeasurable).trans
        (diploid_moments ⟨p i ω, hp i ω⟩ (a i)).1
  have hwithin (ω : Ω) : variance trait (Measure.pi (ν ω)) =
      ∑ i, 2 * (a i) ^ 2 * (p i ω * (1 - p i ω)) := by
    rw [show trait = (fun x ↦ (∑ i, fun y ↦ g i (y i)) x + c) by
      funext x; simp only [trait, Finset.sum_apply],
      variance_add_const .of_discrete, variance_sum_pi (hm ω)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc]
    exact (diploid_moments ⟨p i ω, hp i ω⟩ (a i)).2
  have hLp (i : ι) : MemLp (p i) 2 μ :=
    memLp_of_bounded (.of_forall (hp i)) (hp_meas i).aestronglyMeasurable 2
  have hb : V_B = F * A := by
    have hscaled := hp_indep.comp (fun i (t : ℝ) ↦ 2 * a i * t) (fun _ ↦ by fun_prop)
    change variance (fun ω ↦ ∫ x, trait x ∂Measure.pi (ν ω)) μ = _
    rw [show (fun ω ↦ ∫ x, trait x ∂Measure.pi (ν ω)) =
      (fun ω ↦ (∑ i, fun t ↦ 2 * a i * p i t) ω + c) by
        funext ω; simpa only [Finset.sum_apply] using hmean ω]
    rw [variance_add_const (Finset.aestronglyMeasurable_sum _ fun i _ ↦
      ((hp_meas i).const_mul _).aestronglyMeasurable),
      IndepFun.variance_sum (fun i _ ↦ (hLp i).const_mul _)
        (fun i _ j _ hij ↦ hscaled.indepFun hij)]
    simp only [variance_const_mul, hp_var, A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hheter (i : ι) : (∫ ω, p i ω * (1 - p i ω) ∂μ) =
      (1 - F) * p₀ i * (1 - p₀ i) := by
    have h₂ := variance_eq_sub (hLp i)
    rw [hp_var, hp_mean] at h₂
    simp_rw [mul_sub, mul_one, ← pow_two]
    rw [integral_sub ((hLp i).integrable one_le_two) (hLp i).integrable_sq, hp_mean]
    change F * p₀ i * (1 - p₀ i) = (∫ ω, p i ω ^ 2 ∂μ) - (p₀ i) ^ 2 at h₂
    linear_combination h₂
  have hw : 2 * V_W = (1 - F) * A := by
    have hi (i : ι) : Integrable (fun ω ↦ p i ω * (1 - p i ω)) μ := by
      simp_rw [mul_sub, mul_one, ← pow_two]
      exact ((hLp i).integrable one_le_two).sub (hLp i).integrable_sq
    change 2 * (∫ ω, variance trait (Measure.pi (ν ω)) ∂μ) = _
    simp_rw [hwithin]
    rw [integral_finsetSum _ fun i _ ↦ (hi i).const_mul (2 * (a i) ^ 2)]
    simp only [integral_const_mul, hheter, A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hA : V_B + 2 * V_W = A := by rw [hb, hw]; ring
  have hp₀ (i : ι) : p₀ i ∈ Set.Icc 0 1 := by
    rw [← hp_mean]
    refine ⟨integral_nonneg fun ω ↦ (hp i ω).1, ?_⟩
    simpa using integral_mono ((hLp i).integrable one_le_two) (integrable_const (1 : ℝ))
      (fun ω ↦ (hp i ω).2)
  refine ⟨hb, hw, hA, ?_, ?_, ?_⟩
  · rw [show A = ∑ i, 4 * (a i) ^ 2 * p₀ i * (1 - p₀ i) from rfl,
      Finset.sum_pos_iff_of_nonneg (fun i _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hp₀ i).1) (sub_nonneg.mpr (hp₀ i).2))]
    simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro i
    have h₁ := mul_nonneg (by positivity : 0 ≤ 4 * (a i) ^ 2) (hp₀ i).1
    simp only [mul_pos_iff, not_lt_of_ge h₁, false_and, or_false,
      not_lt_of_ge (by positivity : 0 ≤ 4 * (a i) ^ 2),
      not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 4), (by norm_num : (0 : ℝ) < 4),
      true_and, sq_pos_iff, sub_pos, Set.mem_Ioo, and_assoc]
  · intro hpos
    have hne := ne_of_gt hpos
    change (if V_B + 2 * V_W = 0 then none else some _) = _
    rw [hA]
    simp [hne, hb, mul_div_cancel_right₀ _ hne]
  · intro hzero
    have hvb : V_B = 0 := by rw [hb, hzero, mul_zero]
    have hvw : V_W = 0 := by linarith
    refine ⟨hvb, hvw, ?_⟩
    change (if V_B + 2 * V_W = 0 then none else some _) = _
    simp [hA, hzero]

end Domains.Biology.PopulationGenetics.WrightFStatistics
