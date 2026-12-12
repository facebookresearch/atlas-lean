/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.PresymptomaticSelectionWanted

/-- **Selection coefficient of a mutation under pre-symptomatic transmission.**
In the reduced epidemic model with immediate symptomatic isolation, zero asymptomatic
and symptomatic transmission, and no exposed-stage delay, a pre-symptomatic class with
traits `(βP, f, κP)` has instantaneous per-capita growth `S (1 - f) βP - κP`.
The hypotheses give these class balances for wild-type and mutant densities at time `t`,
with admissible fractions, nonnegative transmission rates, positive progression rates,
and both densities positive. No equation for mutant frequency is assumed.

Writing `qP = Pm / (Pw + Pm)`, its exact derivative is
`(s - S Δf ΔβP) qP (1 - qP)`, where
`s = S (1 - f) ΔβP - S βP Δf - ΔκP`.
For traits scaled by `ε`, the growth-rate difference is
`σ(ε) = ε s - ε² S Δf ΔβP`. Thus `σ'(0) = s`, and the first-order part
of the frequency velocity, with the current frequency fixed, is `s qP (1 - qP)`.
This is the weak-selection meaning of `dqP/dt = s qP (1 - qP)`.

The genetic variation is positive, so the first-order frequency velocity is positive
exactly when `s > 0`. Increasing pre-symptomatic transmission, decreasing the asymptomatic
fraction, and decreasing the progression rate contribute nonnegatively in their favorable
directions; the combined coefficient determines increase. For positive progression rates,
a smaller rate is equivalent to a longer mean pre-symptomatic duration `1 / κP`.

Source: T. Day, S. Gandon, S. Lion and S. P. Otto,
"On the evolutionary epidemiology of SARS-CoV-2", Current Biology (2020),
Figure 2, section "Modeling evolution", Eqs. (1a) and (1b),
https://doi.org/10.1016/j.cub.2020.06.031. -/
theorem_wanted presymptomatic_selection_coefficient
    (S βP f κP ΔβP Δf ΔκP : ℝ)
    (hS : S ∈ Set.Icc (0 : ℝ) 1) (hβP : 0 ≤ βP)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (hκP : 0 < κP)
    (hβPm : 0 ≤ βP + ΔβP) (hfm : f + Δf ∈ Set.Icc (0 : ℝ) 1)
    (hκPm : 0 < κP + ΔκP)
    (Pw Pm : ℝ → ℝ) (t : ℝ) (hPw : 0 < Pw t) (hPm : 0 < Pm t)
    (hWild : HasDerivAt Pw ((S * (1 - f) * βP - κP) * Pw t) t)
    (hMutant : HasDerivAt Pm
      ((S * (1 - (f + Δf)) * (βP + ΔβP) - (κP + ΔκP)) * Pm t) t) :
    let qP := fun τ : ℝ => Pm τ / (Pw τ + Pm τ)
    let s := S * (1 - f) * ΔβP - S * βP * Δf - ΔκP
    let σ := fun ε : ℝ =>
      S * (1 - (f + ε * Δf)) * (βP + ε * ΔβP) - (κP + ε * ΔκP) -
        (S * (1 - f) * βP - κP)
    HasDerivAt qP ((s - S * Δf * ΔβP) * qP t * (1 - qP t)) t ∧
    (∀ ε : ℝ, σ ε = ε * s - ε ^ 2 * S * Δf * ΔβP) ∧
    HasDerivAt σ s 0 ∧
    HasDerivAt (fun ε => σ ε * qP t * (1 - qP t))
      (s * qP t * (1 - qP t)) 0 ∧
    0 < qP t ∧ qP t < 1 ∧ 0 < qP t * (1 - qP t) ∧
    (0 < s * qP t * (1 - qP t) ↔ 0 < s) ∧
    (0 ≤ ΔβP → 0 ≤ S * (1 - f) * ΔβP) ∧
    (Δf ≤ 0 → 0 ≤ -(S * βP * Δf)) ∧
    (ΔκP ≤ 0 → 0 ≤ -ΔκP) ∧
    (1 / κP < 1 / (κP + ΔκP) ↔ ΔκP < 0)

end WantedExt.Biology.PresymptomaticSelectionWanted
