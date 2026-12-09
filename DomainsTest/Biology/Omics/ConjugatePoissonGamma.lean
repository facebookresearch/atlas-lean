/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.ConjugatePoissonGamma

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the conjugate Poisson–gamma subject likelihood

Two cells with unequal library sizes, a nonzero covariate effect, positive non-unit cell
effects and counts `1, 3` exercise all five conclusions. The empty-cell case is also checked.

## References

L. He, J. Davila-Velderrain, T. S. Sumida, D. A. Hafler, M. Kellis and
A. M. Kulminski, "NEBULA is a fast negative binomial mixed model for differential or
co-expression analysis of large-scale multi-subject single-cell data", Communications
Biology 4, 629 (2021), Methods, "Approximation of marginal likelihood in NEBULA-LN",
Eqs. (5)–(6), https://doi.org/10.1038/s42003-021-02146-6.
-/

@[expose] public noncomputable section

namespace DomainsTest.Biology.ConjugatePoissonGamma

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Omics.HierarchicalCountPooled
open WantedExt.Biology.ConjugatePoissonGammaWanted
open scoped BigOperators Nat

private lemma sizes : (fun j => (![1, 2] : Fin 2 → ℝ) j * 2) = ![2, 4] := by
  ext j
  fin_cases j <;> norm_num

private lemma exposures : (fun j => (![1, 2] : Fin 2 → ℝ) j * 2 * ![3, 2] j) =
    ![6, 8] := by
  ext j
  fin_cases j <;> norm_num

private lemma closedForm : subjectLikelihoodClosedForm 3 1 ![2, 4] ![3, 2] ![1, 3] =
    4096 / 3796875 := by
  norm_num [subjectLikelihoodClosedForm, Fin.sum_univ_two, Fin.prod_univ_two,
    show (3 : ℝ) = (3 : ℕ) by norm_num,
    show (7 : ℝ) = (7 : ℕ) by norm_num,
    Real.rpow_neg, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

example : (∫ ω in Set.Ioi (0 : ℝ), pooledLik ![6, 8] ![1, 3] ω * gammaPDFReal 3 1 ω) =
    4096 / 3796875 := by
  have hmodel := conjugate_poisson_gamma_subject_likelihood 2 1
    ![1, 2] (fun _ _ => 1) (fun _ => Real.log 2) 3 1 2
    (fun j => by fin_cases j <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![3, 2] (fun j => by fin_cases j <;> norm_num) ![1, 3]
  have h := hmodel.1
  norm_num [Fin.sum_univ_one, Real.exp_log, sizes, exposures, closedForm] at h
  exact h

example : pooledMarginalLik 3 1 ![6, 8] ![1, 3] = 4096 / 3796875 := by
  have hmodel := conjugate_poisson_gamma_subject_likelihood 2 1
    ![1, 2] (fun _ _ => 1) (fun _ => Real.log 2) 3 1 2
    (fun j => by fin_cases j <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![3, 2] (fun j => by fin_cases j <;> norm_num) ![1, 3]
  have h := hmodel.2.1
  norm_num [Fin.sum_univ_one, Real.exp_log, sizes, exposures, closedForm] at h
  exact h

example (ω : ℝ) : pooledLik ![6, 8] ![1, 3] ω * gammaPDFReal 3 1 ω /
    pooledMarginalLik 3 1 ![6, 8] ![1, 3] = gammaPDFReal 7 15 ω := by
  have hmodel := conjugate_poisson_gamma_subject_likelihood 2 1
    ![1, 2] (fun _ _ => 1) (fun _ => Real.log 2) 3 1 2
    (fun j => by fin_cases j <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![3, 2] (fun j => by fin_cases j <;> norm_num) ![1, 3]
  have h := hmodel.2.2.1 ω
  norm_num [Fin.sum_univ_one, Fin.sum_univ_two, Real.exp_log, exposures] at h
  exact h

example : pooledMarginalLik 3 1 ![2, 4] ![1, 3] = 7680 / 823543 := by
  have hmodel := conjugate_poisson_gamma_subject_likelihood 2 1
    ![1, 2] (fun _ _ => 1) (fun _ => Real.log 2) 3 1 2
    (fun j => by fin_cases j <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![3, 2] (fun j => by fin_cases j <;> norm_num) ![1, 3]
  have h := hmodel.2.2.2.1
  norm_num [Fin.sum_univ_one, Fin.sum_univ_two, Fin.prod_univ_two, Real.exp_log, sizes,
    subjectLikelihoodClosedForm, show (3 : ℝ) = (3 : ℕ) by norm_num,
    show (7 : ℝ) = (7 : ℕ) by norm_num,
    Real.rpow_neg, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  exact h

example : (∫ ω, (Domains.Biology.Omics.NBGammaOverdispersion.countKernel 2 2 ω).real {1} *
    (Domains.Biology.Omics.NBGammaOverdispersion.countKernel 4 2 ω).real {3}
      ∂gammaMeasure 3 1) =
    ∫ u : Fin 2 → ℝ, subjectLikelihoodClosedForm 3 1 ![2, 4] u ![1, 3]
      ∂Measure.pi (fun _ : Fin 2 => gammaMeasure 2 2) := by
  have hmodel := conjugate_poisson_gamma_subject_likelihood 2 1
    ![1, 2] (fun _ _ => 1) (fun _ => Real.log 2) 3 1 2
    (fun j => by fin_cases j <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![3, 2] (fun j => by fin_cases j <;> norm_num) ![1, 3]
  have h := hmodel.2.2.2.2
  simpa [Fin.sum_univ_one, Real.exp_log, Fin.prod_univ_two, sizes,
    show (2 : ℝ) * 2 = 4 by norm_num] using h

example (ω : ℝ) : pooledMarginalLik 3 1 (fun j : Fin 0 => j.elim0) (fun j => j.elim0) = 1 ∧
    pooledLik (fun j : Fin 0 => j.elim0) (fun j => j.elim0) ω * gammaPDFReal 3 1 ω /
      pooledMarginalLik 3 1 (fun j : Fin 0 => j.elim0) (fun j => j.elim0) =
        gammaPDFReal 3 1 ω := by
  have h := conjugate_poisson_gamma_subject_likelihood 0 1
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => Real.log 2) 3 1 2
    (fun j => j.elim0) (by norm_num) (by norm_num) (by norm_num)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  have hm := h.2.1
  have hp := h.2.2.1 ω
  norm_num [subjectLikelihoodClosedForm] at hm hp
  exact ⟨hm, hp⟩

end DomainsTest.Biology.ConjugatePoissonGamma
