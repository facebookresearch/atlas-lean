/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator
public import MathlibExt.Probability.Distributions.Multinomial
import MathlibExt.Probability.Distributions.MultinomialFactorialMoment
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Unbiased estimation of squared linkage disequilibrium from phased counts

The three terms in the estimator correspond to the degree-four monomials in the square of
`f_AB f_ab - f_Ab f_aB`. Each normalized falling-factorial product estimates its monomial.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)

namespace Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator

private theorem sum_estimator_mul_mass {n : ℕ} (hn : 4 ≤ n) {f : Bool × Bool → ℝ}
    (hf : ∑ g, f g = 1) :
    ∑ c ∈ piAntidiag univ n, linkageDiseqSqEstimator c * multinomialReal n f c =
      linkageDiseq f ^ 2 := by
  let diag : Bool × Bool → ℕ := fun g ↦ if g.1 = g.2 then 2 else 0
  let offDiag : Bool × Bool → ℕ := fun g ↦ if g.1 = g.2 then 0 else 2
  let term (k c : Bool × Bool → ℕ) : ℝ :=
    ((∏ g, ((c g).descFactorial (k g) : ℝ)) / n.descFactorial 4) * multinomialReal n f c
  have moment (k : Bool × Bool → ℕ) (hk : ∑ g, k g = 4) :
      ∑ c ∈ piAntidiag univ n, term k c = ∏ g, f g ^ k g :=
    sum_descFactorial_div_mul_multinomialReal k hk hn hf
  have den : (n.descFactorial 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) := by
    rw [← descPochhammer_eval_eq_descFactorial ℝ]
    simp [descPochhammer_succ_eval]
  have splitTerm (c : Bool × Bool → ℕ) (hc : c ∈ piAntidiag univ n) :
      linkageDiseqSqEstimator c * multinomialReal n f c =
        term diag c + term offDiag c - 2 * term 1 c := by
    simp [term, diag, offDiag, linkageDiseqSqEstimator, (mem_piAntidiag.mp hc).1,
      Fintype.prod_prod_type, den, -Nat.descFactorial_succ, Nat.cast_descFactorial_two,
      Nat.descFactorial_one] <;> ring
  rw [sum_congr rfl splitTerm, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    moment diag (by decide), moment offDiag (by decide), moment 1 (by decide)]
  simp [diag, offDiag, Fintype.prod_prod_type, linkageDiseq] <;> ring

/-- **Unbiasedness of the haplotype-count estimator of squared linkage disequilibrium.**
For `n ≥ 4` independent phased haplotypes with nonnegative cell probabilities `f` summing to one,
the expectation of `linkageDiseqSqEstimator` under their multinomial count law (with mass
`multinomialReal n f`) is `(f_AB f_ab - f_Ab f_aB)²`, including when some cells have zero mass.
Ragsdale and Gravel, *Mol. Biol. Evol.* 37 (2020), 923–932, “Estimating Statistics from Phased
Data”, https://doi.org/10.1093/molbev/msz265. -/
theorem integral_linkageDiseqSqEstimator {n : ℕ} (hn : 4 ≤ n) {f : Bool × Bool → ℝ}
    (hf₀ : ∀ g, 0 ≤ f g) (hf : ∑ g, f g = 1) :
    ∫ c, linkageDiseqSqEstimator c ∂(multinomial n f hf₀ hf).toMeasure = linkageDiseq f ^ 2 := by
  let p := multinomial n f hf₀ hf
  let s := piAntidiag (univ : Finset (Bool × Bool)) n
  have hs : p.support ⊆ (s : Set (Bool × Bool → ℕ)) := by
    simp only [p, multinomial, PMF.support_ofFinset]
    exact Set.inter_subset_left
  have hr : p.toMeasure.restrict s = p.toMeasure :=
    Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one s.measurableSet).2
      ((p.toMeasure_apply_eq_one_iff s.measurableSet).2 hs))
  calc
    _ = ∫ c in s, linkageDiseqSqEstimator c ∂p.toMeasure := by rw [hr]
    _ = ∑ c ∈ s, linkageDiseqSqEstimator c * multinomialReal n f c := by
      rw [setIntegral_finset s IntegrableOn.finset]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [measureReal_def, p.toMeasure_apply_singleton c (measurableSet_singleton _),
        multinomial_apply, ENNReal.toReal_ofReal (multinomialReal_nonneg hf₀ c), smul_eq_mul,
        mul_comm]
    _ = _ := sum_estimator_mul_mass hn hf

end Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator
