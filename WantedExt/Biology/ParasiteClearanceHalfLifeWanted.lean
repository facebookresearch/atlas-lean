/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.CompartmentKinetics
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Parasite clearance half-life from log-linear decline

Let `P(t) > 0` be the parasite density of a treated patient at time `t` after the start of
treatment, and suppose that after a lag phase ending at `tlag ≥ 0` the density declines
log-linearly, `log P(t) = c - k (t - tlag)` for `t ≥ tlag`, with clearance rate constant
`k > 0`. Then the parasite clearance half-life, the time for the density to halve during the
log-linear phase, is `t_{1/2} = log 2 / k` (the repository's `halfLife k`), independently of
the starting density and of `tlag`. If the decline is fitted on the base-10 scale with slope
`-s` (`s > 0`), then `k = s log 10` and `t_{1/2} = log₁₀ 2 / s`. The time to clear a density
`P₀` to a detection limit `Pd < P₀` after the lag is `t_{1/2} log₂ (P₀ / Pd)`, so clearance
time depends on initial parasitaemia while the half-life does not. If `log t_{1/2}` is
normally distributed in a population with mean `μ`, the geometric mean half-life is `e^μ`.

Sources: A. P. Phyo, S. Nkhoma, K. Stepniewska, E. A. Ashley, S. Nair, R. McGready et al.,
"Emergence of artemisinin-resistant malaria on the western border of Thailand: a longitudinal
study", The Lancet 379(9830) (2012) 1960–1966, Methods, "Statistical analysis",
https://doi.org/10.1016/S0140-6736(12)60484-X.
-/

@[expose] public section

namespace WantedExt.Biology.ParasiteClearanceHalfLifeWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)

/-- **Parasite clearance half-life from log-linear decline.** Let `P(t) > 0` for `t ≥ 0` (the
parasite density of a treated patient at time `t` after the start of treatment), and let
`log P(t) = c - k (t - tlag)` for `t ≥ tlag`, after a lag phase ending at `tlag ≥ 0`, with
clearance rate constant `k > 0`. Let `t_{1/2} = log 2 / k` (`halfLife k`). Then:

1. for all `t, t' ≥ tlag`, `P(t') = P(t) / 2` exactly when `t' = t + t_{1/2}`: the time for
   the density to halve during the log-linear phase is `t_{1/2}`, independently of the
   starting density and of `tlag`;
2. if the decline is also fitted on the base-10 scale with slope `-s`, `s > 0`, that is
   `log₁₀ P(t) = c' - s (t - tlag)` for `t ≥ tlag`, then `k = s log 10` and
   `t_{1/2} = log₁₀ 2 / s`;
3. for `t ≥ tlag` and a detection limit `0 < Pd < P₀ = P(t)`, the time to clear `P₀` to `Pd`,
   `t_{1/2} log₂ (P₀ / Pd)`, is positive, and for `t' ≥ tlag`, `P(t') = Pd` exactly when
   `t' = t + t_{1/2} log₂ (P₀ / Pd)`;
4. for `Pd > 0`, that clearance time is strictly increasing in `P₀ > Pd`: it depends on the
   initial parasitaemia, while `t_{1/2}` does not;
5. if the half-lives of a population have the law `ν`, and `log t_{1/2}` is normally
   distributed with mean `μ` (the image of `ν` under `log` is the Gaussian law of mean `μ`
   and some variance `v`), then the geometric mean half-life `exp ∫ log t_{1/2} dν` is `e^μ`.

Source: A. P. Phyo, S. Nkhoma, K. Stepniewska, E. A. Ashley, S. Nair, R. McGready et al.,
"Emergence of artemisinin-resistant malaria on the western border of Thailand: a longitudinal
study", The Lancet 379(9830) (2012) 1960–1966, Methods, "Statistical analysis",
https://doi.org/10.1016/S0140-6736(12)60484-X. -/
theorem_wanted parasite_clearance_halfLife {P : ℝ → ℝ} {c k tlag : ℝ}
    (hP : ∀ t, 0 ≤ t → 0 < P t) (htlag : 0 ≤ tlag) (hk : 0 < k)
    (hlog : ∀ t, tlag ≤ t → Real.log (P t) = c - k * (t - tlag)) :
    (∀ t t', tlag ≤ t → tlag ≤ t' → (P t' = P t / 2 ↔ t' = t + halfLife k)) ∧
    (∀ c' s : ℝ, 0 < s → (∀ t, tlag ≤ t → Real.logb 10 (P t) = c' - s * (t - tlag)) →
      k = s * Real.log 10 ∧ halfLife k = Real.logb 10 2 / s) ∧
    (∀ t, tlag ≤ t → ∀ Pd, 0 < Pd → Pd < P t →
      0 < halfLife k * Real.logb 2 (P t / Pd) ∧
        ∀ t', tlag ≤ t' → (P t' = Pd ↔ t' = t + halfLife k * Real.logb 2 (P t / Pd))) ∧
    (∀ Pd, 0 < Pd → StrictMonoOn (fun P₀ ↦ halfLife k * Real.logb 2 (P₀ / Pd)) (Ioi Pd)) ∧
    (∀ (ν : Measure ℝ) (μ : ℝ) (v : ℝ≥0), ν.map Real.log = gaussianReal μ v →
      Real.exp (∫ x, Real.log x ∂ν) = Real.exp μ)

end WantedExt.Biology.ParasiteClearanceHalfLifeWanted
