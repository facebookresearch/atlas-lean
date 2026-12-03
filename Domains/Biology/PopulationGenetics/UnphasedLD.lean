/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Distributions.MultinomialFactorialMoment
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Unbiased estimation of squared linkage disequilibrium from unphased genotypes

An observation is a pair of allele counts, not a haplotype. Two independent haplotypes per
individual give the nine cell probabilities of Table 2 of Ragsdale and Gravel, *Unbiased
Estimation of Linkage Disequilibrium from Unphased Data*, Molecular Biology and Evolution 37
(2020), 923–932, https://doi.org/10.1093/molbev/msz265. The split weights assign the double
heterozygote equally to its two possible phases; they do not infer an individual's phase.
Equation (4) yields a quartic in the nine probabilities. Applying the falling-factorial
substitution (5) to its monomials, rather than plugging in sample proportions, removes the
finite-sample bias. The target is gametic `D²`, not the normalized ratio `r²`.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.UnphasedLD

open Finset MvPolynomial ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq sum_four)

/-- An unphased genotype records only the number of copies of each of the two designated alleles. -/
abbrev Genotype := Fin 3 × Fin 3

/-- Table 2 under random union of gametes: rows count copies of `A`, columns copies of `B`,
from zero to two. The central cell receives both possible phases. -/
noncomputable def genotypeProb (f : Bool × Bool → ℝ) (s : Genotype) : ℝ :=
  let a := f (true, true)
  let b := f (true, false)
  let c := f (false, true)
  let d := f (false, false)
  ![![d^2, 2*c*d, c^2], ![2*b*d, 2*(a*d+b*c), 2*a*c], ![b^2, 2*a*b, a^2]] s.1 s.2

/-- The pair of allele counts observed when two haplotypes are paired. -/
def observation (h k : Bool × Bool) : Genotype :=
  ((if h.1 then 1 else 0) + (if k.1 then 1 else 0),
   (if h.2 then 1 else 0) + (if k.2 then 1 else 0))

/-- The nine probabilities are the pushforward of the product of the two haplotype laws by
`observation`. The two orders of any distinct pair are both counted. -/
theorem genotypeProb_eq_sum (f : Bool × Bool → ℝ) (s : Genotype) :
    genotypeProb f s = ∑ h, ∑ k, if observation h k = s then f h * f k else 0 := by
  obtain ⟨i, j⟩ := s
  fin_cases i <;> fin_cases j <;>
    norm_num [genotypeProb, observation, Fintype.sum_prod_type, Fintype.sum_bool, Prod.ext_iff] <;>
    ring

/-- The fraction of the two allele copies matching the designated allele (`true`) or its
alternative (`false`). The split weight of a haplotype is the product of the two fractions. -/
noncomputable def alleleFraction (a : Bool) (i : Fin 3) : ℝ :=
  if a then (i.val : ℝ) / 2 else 1 - (i.val : ℝ) / 2

/-- The four split-phase weights, as linear forms in the nine indeterminates. -/
noncomputable def splitWeight (h : Bool × Bool) : MvPolynomial Genotype ℝ :=
  ∑ s, C (alleleFraction h.1 s.1 * alleleFraction h.2 s.2) * X s

/-- Twice the determinant of the split weights is gametic `D` under independent pairing.
The normalization is essential: the left side before normalizing equals `D * (∑ h, f h)²`. -/
theorem twice_split_determinant {f : Bool × Bool → ℝ} (hf : ∑ h, f h = 1) :
    2 * linkageDiseq (fun h => eval (genotypeProb f) (splitWeight h)) = linkageDiseq f := by
  rw [sum_four] at hf
  calc
    _ = linkageDiseq f * (f (true,true) + f (true,false) + f (false,true) + f (false,false))^2 := by
      norm_num [linkageDiseq, splitWeight, Fintype.sum_prod_type, Fin.sum_univ_three,
        alleleFraction, genotypeProb]
      ring
    _ = _ := by rw [hf]; ring

/-- The quartic in the nine genotype probabilities before the sampling correction. -/
noncomputable def squaredLDPolynomial : MvPolynomial Genotype ℝ :=
  C 4 * (splitWeight (true, true) * splitWeight (false, false) -
    splitWeight (true, false) * splitWeight (false, true))^2

private theorem split_linear (h : Bool × Bool) : (splitWeight h).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

/-- Every monomial of the unphased squared-LD polynomial has total degree four. -/
theorem squaredLDPolynomial_homogeneous : squaredLDPolynomial.IsHomogeneous 4 :=
  ((((split_linear _).mul (split_linear _)).sub
    ((split_linear _).mul (split_linear _))).pow 2).C_mul 4

/-- For a histogram of `n` individuals, replace each monomial of degree four by the product
of the cell falling factorials divided by `(n)₄`. No haplotype phase is an input. Only `n ≥ 4`
has the sampling interpretation; Lean's division by zero returns zero otherwise. -/
noncomputable def squaredLDEstimator (n : ℕ) (N : Genotype → ℕ) : ℝ :=
  ∑ α ∈ squaredLDPolynomial.support, squaredLDPolynomial.coeff α *
    ((∏ s, ((N s).descFactorial (α s) : ℝ)) / n.descFactorial 4)

private theorem sum_genotypeProb {f : Bool × Bool → ℝ} (hf : ∑ h, f h = 1) :
    ∑ s, genotypeProb f s = 1 := by
  rw [← one_pow 2, ← hf, sum_four]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, genotypeProb]
  ring

private theorem genotypeProb_nonneg {f : Bool × Bool → ℝ} (hf : ∀ h, 0 ≤ f h) (s : Genotype) :
    0 ≤ genotypeProb f s := by
  rw [genotypeProb_eq_sum]
  refine sum_nonneg fun h _ => sum_nonneg fun k _ => ?_
  exact ite_nonneg (mul_nonneg (hf h) (hf k)) le_rfl

/-- For `n ≥ 4` independently sampled diploids formed by random union of gametes, the nine
unphased count probabilities are multinomial. Their expectation of the falling-factorial
estimator is exactly the squared gametic linkage disequilibrium for every haplotype law,
including laws with zero cells. The first two conclusions certify that the weights in this
expectation form a probability distribution. -/
theorem unbiased_squaredLD {n : ℕ} (hn : 4 ≤ n) {f : Bool × Bool → ℝ}
    (hpos : ∀ h, 0 ≤ f h) (hf : ∑ h, f h = 1) :
    (∀ s, 0 ≤ genotypeProb f s) ∧ (∑ s, genotypeProb f s = 1) ∧
      ∑ N ∈ piAntidiag univ n, squaredLDEstimator n N * multinomialReal n (genotypeProb f) N =
        linkageDiseq f ^ 2 := by
  have hg := sum_genotypeProb hf
  refine ⟨genotypeProb_nonneg hpos, hg, ?_⟩
  have deg (α : Genotype →₀ ℕ) (hα : α ∈ squaredLDPolynomial.support) : ∑ s, α s = 4 := by
    rw [squaredLDPolynomial_homogeneous.degree_eq_sum_deg_support hα]
    symm
    exact sum_subset (subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  calc
    _ = eval (genotypeProb f) squaredLDPolynomial := by
      simp only [squaredLDEstimator, sum_mul, mul_assoc]
      rw [sum_comm, eval_eq']
      refine sum_congr rfl fun α hα => ?_
      rw [← mul_sum, sum_descFactorial_div_mul_multinomialReal _ (deg α hα) hn hg]
    _ = _ := by
      have h := congrArg (fun x : ℝ => x^2) (twice_split_determinant hf)
      simp only [squaredLDPolynomial, map_mul, map_pow, map_sub, eval_C]
      simpa only [linkageDiseq, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using h

open MeasureTheory

/-- In any probability experiment with independent unphased observations of the random-union
law, applying the estimator to their actual sample counts has expectation `D²`. -/
theorem integral_squaredLDEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure Genotype} [IsProbabilityMeasure ν] {n : ℕ} (hn : 4 ≤ n)
    {X : Fin n → Ω → Genotype} (hlaw : ∀ i, HasLaw (X i) ν P) (hi : iIndepFun X P)
    {f : Bool × Bool → ℝ} (hpos : ∀ h, 0 ≤ f h) (hf : ∑ h, f h = 1)
    (hν : ∀ s, ν.real {s} = genotypeProb f s) :
    ∫ ω, squaredLDEstimator n (fun s => #{i | X i ω = s}) ∂P = linkageDiseq f ^ 2 := by
  let g := genotypeProb f
  let M := multinomial n g (genotypeProb_nonneg hpos) (sum_genotypeProb hf)
  have hhist : HasLaw (fun ω s => #{i | X i ω = s}) M.toMeasure P := by
    convert hi.hasLaw_fin_histogram hlaw using 1
    simp [M, g, hν]
  have hsupport : M.support ⊆ ↑(piAntidiag univ n : Finset (Genotype → ℕ)) := by
    intro x hx
    by_contra h
    exact hx (by simp [M, multinomial_apply, multinomialReal_of_notMem h])
  have hrest : M.toMeasure.restrict ↑(piAntidiag univ n : Finset (Genotype → ℕ)) = M.toMeasure := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    apply (M.toMeasure_apply_eq_zero_iff (Set.to_countable _).measurableSet).mpr
    exact Set.disjoint_left.mpr fun x hx hxc => hxc (hsupport hx)
  calc
    _ = ∫ N, squaredLDEstimator n N ∂M.toMeasure :=
      hhist.integral_comp (measurable_of_countable _).aestronglyMeasurable
    _ = ∫ N in ↑(piAntidiag univ n : Finset (Genotype → ℕ)),
        squaredLDEstimator n N ∂M.toMeasure := by rw [hrest]
    _ = _ := by
      rw [setIntegral_finset _ IntegrableOn.finset, ← (unbiased_squaredLD hn hpos hf).2.2]
      refine sum_congr rfl fun N _ => ?_
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [M, g, multinomial_apply, ENNReal.toReal_ofReal
        (multinomialReal_nonneg (genotypeProb_nonneg hpos) _), mul_comm]

end Domains.Biology.PopulationGenetics.UnphasedLD
