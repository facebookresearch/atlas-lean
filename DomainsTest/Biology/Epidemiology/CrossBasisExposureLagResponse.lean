/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CrossBasisExposureLagResponse

/-!
# Numerical regressions for the cross-basis exposure–lag–response model

A corollary for two months, two exposure and lag bases, and three lags exercises all ten
conclusions under the model hypotheses. The exposure bases are linear and quadratic,
the populations are positive, and the reference contrasts and coefficients are nonzero.

Source: R. Lowe, A. Gasparrini, C. J. Van Meerbeeck et al., "Nonlinear and delayed impacts
of climate on dengue risk in Barbados: A modelling study", PLoS Medicine 15 (2018),
e1002613, Methods ("Model framework", "Exposure–lag–response model"), Eq. (1),
https://doi.org/10.1371/journal.pmed.1002613.
-/

namespace DomainsTest.Biology.CrossBasisExposureLagResponse

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.CrossBasisExposureLagResponseWanted

private def coefficients (j k : Fin 2) : ℝ :=
  if j = 0 then if k = 0 then 1 else 3 else if k = 0 then 2 else 4

private def exposureBasis (j : Fin 2) (u : ℝ) : ℝ :=
  if j = 0 then u else u ^ 2

private def lagBasis (k : Fin 2) (l : Fin 3) : ℝ :=
  if k = 0 then 1 else (l.val : ℝ) + 1

private def history (t : ℤ) : ℝ := (t : ℝ) + 4

private def population (t : Fin 2) : ℝ := 2 + (t.val : ℝ)

example (Ω : Type*) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (ρ μ : Fin 2 → Ω → ℝ) (y : Fin 2 → Ω → ℕ)
    (α : ℝ) (a : ℕ → Ω → ℝ) (v : Fin 2 → Ω → ℝ) (covariates : Fin 2 → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hρ : ∀ t, ∀ᵐ ω ∂prob, 0 < ρ t ω)
    (hρ_measurable : ∀ t, Measurable (ρ t))
    (hμ_measurable : ∀ t, Measurable (μ t))
    (hy_measurable : ∀ t, Measurable (y t))
    (ha_measurable : ∀ m, m < 12 → Measurable (a m))
    (hv_measurable : ∀ s, Measurable (v s))
    (hmean : ∀ t, μ t =ᵐ[prob] fun ω => population t * ρ t ω)
    (hcount : ∀ t, condDistrib (y t) (μ t) prob =ᵐ[prob.map (μ t)]
      fun z => negBinomialMeasure 2 z)
    (hseasonal : ∀ m : Fin 11,
      condDistrib (fun ω => a (m.val + 1) ω - a m.val ω)
        (fun ω => fun i : Fin (m.val + 1) => a i.val ω) prob
        =ᵐ[prob.map (fun ω => fun i : Fin (m.val + 1) => a i.val ω)] fun _ => ν)
    (hinterannual : ∀ e : Equiv.Perm (Fin 2),
      IdentDistrib (fun ω s => v (e s) ω) (fun ω s => v s ω) prob prob)
    (hlogRate : ∀ t, ∀ᵐ ω ∂prob, Real.log (ρ t ω) =
      α + a (t.val % 12) ω + v t ω + covariates t +
        delayedEffect 2 2 2 coefficients exposureBasis lagBasis history ((t.val : ℤ) + 1)) :
    (∀ t : Fin 2, ∀ᵐ ω ∂prob,
      0 < μ t ω ∧
      Real.log (μ t ω) = Real.log (population t) + Real.log (ρ t ω) ∧
      IsProbabilityMeasure (negBinomialMeasure 2 (μ t ω)) ∧
      (∫ n : ℕ, (n : ℝ) ∂negBinomialMeasure 2 (μ t ω)) = μ t ω ∧
      Real.log (ρ t ω) = α + a (t.val % 12) ω + v t ω + covariates t +
        if t = 0 then 514 else 789) ∧
    delayedEffect 2 2 2 coefficients exposureBasis lagBasis history 1 = 514 ∧
    delayedEffect 2 2 2 (fun j k => coefficients j k + 2 * coefficients j k)
      exposureBasis lagBasis history 1 = 1542 ∧
    Fintype.card (Fin 2 × Fin 2) = 4 ∧
    lagContrast 2 2 2 coefficients exposureBasis lagBasis 3 1 1 = 94 ∧
    Real.exp 94 = Real.exp 116 / Real.exp 22 ∧
    cumulativeContrast 2 2 2 coefficients exposureBasis lagBasis 3 1 = 282 ∧
    delayedEffect 1 2 2 (fun _ k => if k = 0 then 2 else 3)
      (fun _ u => u) lagBasis history 1 = 90 ∧
    response 2 3 2 (fun j k => if j = 0 then (k.val : ℝ) + 1 else 2 * k.val + 3)
      exposureBasis (fun k r => if k = r then 1 else 0) 3 2 = 72 ∧
    crossBasis 2 3 2 exposureBasis (fun k r => if k = r then 1 else 0) history 1 1 2 = 9 := by
  have hP : ∀ t, 0 < population t := fun t =>
    add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg t.val)
  have h := crossBasisExposureLagResponse Ω prob 2 2 2 2 2 (by decide) (by decide)
    coefficients exposureBasis lagBasis history population ρ μ y 2 α a v id covariates ν
    hP hρ (by norm_num) hρ_measurable hμ_measurable hy_measurable ha_measurable
    hv_measurable hmean hcount hseasonal hinterannual hlogRate
  rcases h with ⟨hmodel, hexpansion, hlinear, hcard, hcontrast, hrisk, hcumulative,
    hdistributed, hindicator, hhistory⟩
  refine ⟨?_, ?_, ?_, hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · convert hmodel 0 using 1
      norm_num [crossBasis, coefficients, exposureBasis, lagBasis, history,
        population, Fin.sum_univ_succ]
    · convert hmodel 1 using 1
      norm_num [crossBasis, coefficients, exposureBasis, lagBasis, history,
        population, Fin.sum_univ_succ]
  · rw [hexpansion]
    norm_num [crossBasis, coefficients, exposureBasis, lagBasis, history, Fin.sum_univ_succ]
  · rw [hlinear, hexpansion]
    norm_num [crossBasis, coefficients, exposureBasis, lagBasis, history, Fin.sum_univ_succ]
  · rw [hcontrast]
    norm_num [coefficients, exposureBasis, lagBasis, Fin.sum_univ_succ]
  · convert hrisk 3 1 5 1 using 1 <;>
      norm_num [lagContrast, response, coefficients, exposureBasis, lagBasis, Fin.sum_univ_succ]
  · rw [hcumulative]
    norm_num [coefficients, exposureBasis, lagBasis, Fin.sum_univ_succ]
  · rw [hdistributed]
    norm_num [lagBasis, history, Fin.sum_univ_succ]
  · rw [hindicator]
    norm_num [exposureBasis, Fin.sum_univ_succ]
  · rw [hhistory]
    norm_num [exposureBasis, history]

end DomainsTest.Biology.CrossBasisExposureLagResponse
