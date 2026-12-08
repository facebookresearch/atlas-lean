/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Tactic.Linarith

/-!
# Parasite clearance half-life from log-linear decline

Let `P(t) > 0` be the parasite density of a treated patient at time `t` after the start of
treatment, and suppose that after a lag phase ending at `tlag ≥ 0` the density declines
log-linearly, `log P(t) = c - k (t - tlag)` for `t ≥ tlag`, with clearance rate constant
`k > 0`. Then the parasite clearance half-life, the time for the density to halve during the
log-linear phase, is `t_{1/2} = log 2 / k` (the repository's `halfLife k`), independently of
the starting density and of `tlag`. If `log t_{1/2}` is normally distributed in a population
with mean `μ` and any nonnegative variance, the geometric mean half-life is `e^μ`.
The population law may have negative support because `Real.log` is defined on all reals.

Sources: A. P. Phyo, S. Nkhoma, K. Stepniewska, E. A. Ashley, S. Nair, R. McGready et al.,
"Emergence of artemisinin-resistant malaria on the western border of Thailand: a longitudinal
study", The Lancet 379(9830) (2012) 1960–1966, Methods, "Statistical analysis",
https://doi.org/10.1016/S0140-6736(12)60484-X.
-/

@[expose] public section

namespace WantedExt.Biology.ParasiteClearanceHalfLifeWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)

/-- **Parasite clearance half-life from log-linear decline.** Let `P(t) > 0` for `t ≥ 0` (the
parasite density of a treated patient at time `t` after the start of treatment), and let
`log P(t) = c - k (t - tlag)` for `t ≥ tlag`, after a lag phase ending at `tlag ≥ 0`, with
clearance rate constant `k > 0`. Let `t_{1/2} = log 2 / k` (`halfLife k`). Then:

1. for all `t, t' ≥ tlag`, `P(t') = P(t) / 2` exactly when `t' = t + t_{1/2}`: the time for
   the density to halve during the log-linear phase is `t_{1/2}`, independently of the
   starting density and of `tlag`;
2. if the half-lives of a population have a law `ν` on `ℝ` whose image under `Real.log` is the
   Gaussian law of mean `μ` and some variance `v ≥ 0` (`v = 0`, a point mass, included), then
   the geometric mean half-life `exp ∫ log t_{1/2} dν` is `e^μ`. `Real.log` is defined on all
   of `ℝ` (with `log x = log |x|` and `log 0 = 0`), so `ν` is not required to live on the
   positive reals.

Source: A. P. Phyo, S. Nkhoma, K. Stepniewska, E. A. Ashley, S. Nair, R. McGready et al.,
"Emergence of artemisinin-resistant malaria on the western border of Thailand: a longitudinal
study", The Lancet 379(9830) (2012) 1960–1966, Methods, "Statistical analysis",
https://doi.org/10.1016/S0140-6736(12)60484-X. -/
public theorem parasite_clearance_halfLife {P : ℝ → ℝ} {c k tlag : ℝ}
    (hP : ∀ t, 0 ≤ t → 0 < P t) (htlag : 0 ≤ tlag) (hk : 0 < k)
    (hlog : ∀ t, tlag ≤ t → Real.log (P t) = c - k * (t - tlag)) :
    (∀ t t', tlag ≤ t → tlag ≤ t' → (P t' = P t / 2 ↔ t' = t + halfLife k)) ∧
    (∀ (ν : Measure ℝ) (μ : ℝ) (v : ℝ≥0), ν.map Real.log = gaussianReal μ v →
      Real.exp (∫ x, Real.log x ∂ν) = Real.exp μ)
    := by
  constructor
  · intro t t' ht ht'
    have hp := hP t (htlag.trans ht)
    have hp' := hP t' (htlag.trans ht')
    have hdiv := Real.log_div hp.ne' (by norm_num : (2 : ℝ) ≠ 0)
    have hhalf : halfLife k * k = Real.log 2 := by
      exact div_mul_cancel₀ _ hk.ne'
    constructor
    · intro h
      have heq := congrArg Real.log h
      rw [hlog t' ht', hdiv, hlog t ht] at heq
      have hdiff : t' - t = Real.log 2 / k := by
        apply (eq_div_iff hk.ne').2
        nlinarith
      change t' = t + Real.log 2 / k
      linarith
    · intro h
      apply Real.log_injOn_pos hp' (div_pos hp (by norm_num))
      rw [hlog t' ht', hdiv, hlog t ht, h]
      nlinarith
  · intro ν μ v hν
    have hmap := integral_map_of_stronglyMeasurable (μ := ν)
      Real.measurable_log (f := fun x : ℝ ↦ x) stronglyMeasurable_id
    rw [hν, integral_id_gaussianReal] at hmap
    rw [← hmap]

end WantedExt.Biology.ParasiteClearanceHalfLifeWanted
