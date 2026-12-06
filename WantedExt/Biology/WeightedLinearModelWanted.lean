/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Moments.Variance

/-! # Weighted linear model for maternal and fetal genetic effects -/

@[expose] public section

namespace WantedExt.Biology.WeightedLinearModelWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open scoped ProbabilityTheory

/-- Number of copies of the effect allele `true` at a biallelic autosomal locus. -/
def alleleCount (g : Bool × Bool) : ℝ :=
  (if g.1 then 1 else 0) + (if g.2 then 1 else 0)

/-- Joint law of a mother and her child: the mother has Hardy–Weinberg law `offspring G`,
she transmits one allele by Mendelian segregation, and the paternal allele is an independent
gamete from the same population. By `offspring_apply`, her two alleles are independent with
law `gamete G`. -/
noncomputable def motherChildLaw (G : PMF (Bool × Bool)) :
    PMF ((Bool × Bool) × (Bool × Bool)) :=
  (offspring G).bind fun mother =>
    (transmit mother).bind fun a =>
      (gamete G).map fun b => (mother, (a, b))

/-- The weighted linear model for maternal and fetal effects on a perinatal trait at one
biallelic autosomal SNP. Random mating, Hardy–Weinberg proportions, and Mendelian inheritance
are specified by `hLaw`. The trait is `Y = βf * Gown + βm * Gmother + e`, with residual
uncorrelated with both allele counts. The common genotype variance is positive, so the
population least-squares slopes (with an intercept) are defined by covariance divided by
variance. They are `βf + βm / 2` and `βm + βf / 2`, and the inverse transformation recovers
the population effects.

The same transformation defines adjusted sample estimators `Af` and `Am`; these are not
asserted to equal the population effects. Their variance formulas include the covariance
correction for overlapping samples and specialize to the independent-estimator case implied
by independent GWAS samples. The residual and estimators have finite second moments;
measurable allele counts are bounded and hence also have finite second moments.

Source: N. M. Warrington, R. N. Beaumont, M. Horikoshi et al., "Maternal and fetal genetic
effects on birth weight and their relevance to cardio-metabolic risk factors", Nature
Genetics 51 (2019), 804–814, Results and Methods, "Approximation of the SEM for genome-wide
analyses", https://doi.org/10.1038/s41588-019-0403-1. -/
public theorem_wanted weightedLinearModel
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : PMF (Bool × Bool)) (own mother : Ω → Bool × Bool)
    (hOwn : Measurable own) (hMother : Measurable mother)
    (hLaw : μ.map (fun ω => (mother ω, own ω)) = (motherChildLaw G).toMeasure)
    (βf βm : ℝ) (e : Ω → ℝ) (he : MemLp e 2 μ)
    (heOwn : cov[e, fun ω => alleleCount (own ω); μ] = 0)
    (heMother : cov[e, fun ω => alleleCount (mother ω); μ] = 0)
    (hVar : 0 < Var[fun ω => alleleCount (own ω); μ])
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (Uf Um : S → ℝ) (hUf : MemLp Uf 2 ν) (hUm : MemLp Um 2 ν) :
    let Gown := fun ω => alleleCount (own ω)
    let Gmother := fun ω => alleleCount (mother ω)
    let Y := fun ω => βf * Gown ω + βm * Gmother ω + e ω
    let bf := cov[Y, Gown; μ] / Var[Gown; μ]
    let bm := cov[Y, Gmother; μ] / Var[Gmother; μ]
    let Af := fun s => (4 / 3 : ℝ) * Uf s - (2 / 3 : ℝ) * Um s
    let Am := fun s => (4 / 3 : ℝ) * Um s - (2 / 3 : ℝ) * Uf s
    Var[Gown; μ] = Var[Gmother; μ] ∧
    cov[Gown, Gmother; μ] = (1 / 2 : ℝ) * Var[Gown; μ] ∧
    bf = βf + (1 / 2 : ℝ) * βm ∧
    bm = βm + (1 / 2 : ℝ) * βf ∧
    (4 / 3 : ℝ) * bf - (2 / 3 : ℝ) * bm = βf ∧
    (4 / 3 : ℝ) * bm - (2 / 3 : ℝ) * bf = βm ∧
    Var[Af; ν] = (16 / 9 : ℝ) * Var[Uf; ν] + (4 / 9 : ℝ) * Var[Um; ν] -
      (16 / 9 : ℝ) * cov[Uf, Um; ν] ∧
    Var[Am; ν] = (16 / 9 : ℝ) * Var[Um; ν] + (4 / 9 : ℝ) * Var[Uf; ν] -
      (16 / 9 : ℝ) * cov[Uf, Um; ν] ∧
    (IndepFun Uf Um ν →
      Var[Af; ν] = (16 / 9 : ℝ) * Var[Uf; ν] + (4 / 9 : ℝ) * Var[Um; ν] ∧
      Var[Am; ν] = (16 / 9 : ℝ) * Var[Um; ν] + (4 / 9 : ℝ) * Var[Uf; ν])

end WantedExt.Biology.WeightedLinearModelWanted
