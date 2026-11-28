/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Binomial

/-!
# Allele-frequency likelihood from read counts and hard genotype calls

Mathieson et al., *Genome-wide patterns of selection in 230 ancient Eurasians* (2015),
Methods, “Genome-wide scan for selection”, <https://doi.org/10.1038/nature16152>.
At a biallelic site, `true` denotes the reference allele. Condition on the read depths.
Each read-only individual draws **one** diploid Hardy–Weinberg genotype shared by all
its reads. Reads independently sample either copy with equal probability and have a symmetric
allele-flip probability `ε` (the study uses `0.001`). The separate hard-call group reports
only its total reference-allele count, not a labeled vector of diploid genotypes.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg

namespace Domains.Biology.StatisticalGenetics.ReadGenotypeLikelihood

/-- Probability of calling the reference allele in a read of a heterozygote. -/
abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Conditional reference-read probability under equal sampling of the two homologues
and symmetric error: `1-ε`, `1/2`, or `ε` according to the genotype. -/
def readSuccess (ε : I) : Bool × Bool → I
  | (true, true) => unitInterval.symm ε
  | (false, false) => ε
  | _ => half

/-- Law of the reference-read count among `t` reads. Marginalize the conditional binomial
law over the two independent alleles of a single individual's latent genotype. -/
def readCountLaw (p ε : I) (t : ℕ) : PMF ℕ :=
  (iidGenotype (bernoulliMeasure true false p).toPMF).bind fun g =>
    (binomial t (readSuccess ε g)).toPMF

/-- The three-term read likelihood. The factor two collects the two orders of a
heterozygote and does not count reads. The binomial masses include the count coefficients. -/
theorem readCountLaw_apply (p ε : I) (t r : ℕ) :
    (readCountLaw p ε t r).toReal =
      (p : ℝ) ^ 2 * (binomial t (unitInterval.symm ε)).real {r} +
      2 * p * (1 - p) * (binomial t half).real {r} +
      (1 - (p : ℝ)) ^ 2 * (binomial t ε).real {r} := by
  rw [readCountLaw, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, iidGenotype_apply, ENNReal.toReal_mul,
    Measure.toPMF_apply, ← measureReal_def, readSuccess]
  simp [bernoulliMeasure_real_apply _ (measurableSet_singleton _), unitInterval.coe_symm_eq]
  ring

/-- Draw a homologue uniformly, then flip its allele with probability `ε`. This calculation
explains why the heterozygote read probability is one half even when `ε` is nonzero. -/
theorem readSuccess_eq_average (ε : I) (g : Bool × Bool) :
    (readSuccess ε g : ℝ) =
      ((if g.1 then 1 - (ε : ℝ) else ε) + (if g.2 then 1 - (ε : ℝ) else ε)) / 2 := by
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;> simp [readSuccess, half, unitInterval.coe_symm_eq]

/-- Joint observed-data law at fixed depths: the aggregate reference count in `2*n` called
chromosomes is binomial, independently of the read counts of the further individuals. -/
def observedLaw {m : ℕ} (p ε : I) (n : ℕ) (t : Fin m → ℕ) : Measure (ℕ × (Fin m → ℕ)) :=
  (binomial (2 * n) p).prod (Measure.pi fun i => (readCountLaw p ε (t i)).toMeasure)

instance {m : ℕ} (p ε : I) (n : ℕ) (t : Fin m → ℕ) :
    IsProbabilityMeasure (observedLaw p ε n t) := by
  unfold observedLaw
  infer_instance

private theorem observedLaw_mass {m : ℕ} (p ε : I) (n x : ℕ) (t r : Fin m → ℕ) :
    (observedLaw p ε n t).real {(x, r)} = (binomial (2 * n) p).real {x} *
      ∏ i, (readCountLaw p ε (t i) (r i)).toReal := by
  rw [observedLaw, ← Set.singleton_prod_singleton, measureReal_prod_prod,
    measureReal_def (Measure.pi _), Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Mathieson et al.'s observed-data likelihood: the singleton mass is the binomial
probability of the aggregate call count times one three-genotype mixture per read-only
individual. It is normalized over the data, not over the parameter `p`. -/
theorem observedLaw_likelihood {m : ℕ} (p ε : I) (n x : ℕ) (t r : Fin m → ℕ) :
    (observedLaw p ε n t).real {(x, r)} = (binomial (2 * n) p).real {x} * ∏ i,
      ((p : ℝ) ^ 2 * (binomial (t i) (unitInterval.symm ε)).real {r i} +
        2 * p * (1 - p) * (binomial (t i) half).real {r i} +
        (1 - (p : ℝ)) ^ 2 * (binomial (t i) ε).real {r i}) := by
  simp only [observedLaw_mass, readCountLaw_apply]

/-- A read count above its given depth has zero mass at all allele frequencies and error rates. -/
theorem readCountLaw_zero_of_lt (p ε : I) {t r : ℕ} (h : t < r) : readCountLaw p ε t r = 0 := by
  have hreal : (readCountLaw p ε t r).toReal = 0 := by
    simp [readCountLaw_apply, binomial_real_singleton, Nat.choose_eq_zero_of_lt h]
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (PMF.apply_ne_top _ _)

/-- An individual with zero read depth contributes a unit factor for zero observed reads. -/
@[simp] theorem readCountLaw_zero_depth (p ε : I) : (readCountLaw p ε 0 0).toReal = 1 := by
  simp only [readCountLaw_apply, binomial_real_zero, pow_zero, mul_one]
  ring

private theorem binomial_pos {q : I} (hq : (q : ℝ) ∈ Set.Ioo 0 1) {t r : ℕ} (hr : r ≤ t) :
    0 < (binomial t q).real {r} := by
  rw [binomial_real_singleton]
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hr) (pow_pos hq.1 _))
    (pow_pos (sub_pos.mpr hq.2) _)

/-- At an interior error rate every feasible read count has positive probability at *every*
population frequency, even when one of the two alleles is absent. No positive likelihood
is assigned to a count above depth. -/
theorem readCountLaw_pos_iff (p ε : I) (hε : (ε : ℝ) ∈ Set.Ioo 0 1) (t r : ℕ) :
    0 < (readCountLaw p ε t r).toReal ↔ r ≤ t := by
  constructor
  · intro h
    by_contra! hbad
    rw [readCountLaw_zero_of_lt p ε hbad, ENNReal.toReal_zero] at h
    exact (lt_irrefl _ h)
  · intro hr
    rw [readCountLaw_apply]
    have A := binomial_pos (q := unitInterval.symm ε)
      (show 1 - (ε : ℝ) ∈ Set.Ioo 0 1 from ⟨sub_pos.mpr hε.2, sub_lt_self _ hε.1⟩) hr
    have B := binomial_pos (q := half) (by norm_num [half, Set.mem_Ioo]) hr
    have C := binomial_pos hε hr
    have hp := p.2.1
    have hc := sub_nonneg.mpr p.2.2
    rcases hp.eq_or_lt with hz | hp'
    · simp [← hz, C]
    · positivity

/-- At interior allele frequency and interior read error, the joint support is exactly
`0 ≤ x ≤ 2*n`, `0 ≤ rᵢ ≤ tᵢ`; all counts here are natural numbers. -/
theorem likelihood_pos_iff {m : ℕ} (p ε : I) (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    (hε : (ε : ℝ) ∈ Set.Ioo 0 1) (n x : ℕ) (t r : Fin m → ℕ) :
    0 < (observedLaw p ε n t).real {(x, r)} ↔ x ≤ 2 * n ∧ ∀ i, r i ≤ t i := by
  rw [observedLaw_mass]
  constructor
  · intro h
    constructor
    · by_contra! hbad
      simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt hbad] at h
    · intro i
      by_contra! hbad
      have hi : (readCountLaw p ε (t i) (r i)).toReal = 0 := by
        rw [readCountLaw_zero_of_lt p ε hbad, ENNReal.toReal_zero]
      rw [prod_eq_zero (mem_univ i) hi, mul_zero] at h
      exact lt_irrefl _ h
  · rintro ⟨hx, hr⟩
    exact mul_pos (binomial_pos hp hx)
      (prod_pos fun i _ => (readCountLaw_pos_iff p ε hε _ _).mpr (hr i))

/-- Aggregate calls versus a labeled vector `g` of unphased diploid reference dosages.
They have the same frequency-dependent factor, but different multiplicities: `choose(2n,X)`
for the aggregate and one factor `choose(2,gᵢ)` (two only for heterozygotes) for each call.
Cross multiplication is valid also at `p=0,1`, where dividing likelihoods can fail. -/
theorem aggregate_vs_labeled_calls {n : ℕ} (p : I) (g : Fin n → Fin 3) :
    ((2 * n).choose (∑ i, (g i : ℕ)) : ℝ) * (∏ i, (binomial 2 p).real {(g i : ℕ)}) =
      (∏ i, ((2 : ℕ).choose (g i) : ℝ)) * (binomial (2 * n) p).real {∑ i, (g i : ℕ)} := by
  have hsum : (∑ i, (2 - (g i : ℕ))) = 2 * n - ∑ i, (g i : ℕ) := by
    rw [sum_tsub_distrib univ (fun i _ => Nat.le_of_lt_succ (g i).isLt)]
    simp [Nat.mul_comm]
  simp only [binomial_real_singleton, prod_mul_distrib, prod_pow_eq_pow_sum, hsum]
  ring

/-- Continuity in the population allele frequency on the closed interval: the aggregate
binomial mass and the genotype weights are polynomials, while the conditional read masses
are constant in that frequency. -/
theorem continuous_likelihood {m : ℕ} (ε : I) (n x : ℕ) (t r : Fin m → ℕ) :
    Continuous fun p : I => (observedLaw p ε n t).real {(x, r)} := by
  simp only [observedLaw_likelihood, binomial_real_singleton]
  fun_prop

/-- An MLE exists on the closed interval, including the endpoints. It need not be unique,
for example if there are no hard calls and every sequencing depth is zero. -/
theorem exists_max_likelihood {m : ℕ} (ε : I) (n x : ℕ) (t r : Fin m → ℕ) :
    ∃ p : I, ∀ q : I, (observedLaw q ε n t).real {(x, r)} ≤
      (observedLaw p ε n t).real {(x, r)} := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_likelihood ε n x t r).continuousOn
  exact ⟨p, fun q => hp (Set.mem_univ q)⟩

end Domains.Biology.StatisticalGenetics.ReadGenotypeLikelihood
