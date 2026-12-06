/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Square-law activation of KCNQ channels by PIP2

Phosphatidylinositol 4,5-bisphosphate (PIP2) binds a channel site that
equilibrates fast compared with changes in the free membrane density `c(t)`,
with dissociation constant `Kd > 0`, giving the bound fraction
`b(t) = c(t) / (Kd + c(t))`. In the square-law model the KCNQ2/3 current,
relative to its maximum, is `I(t) / Imax = b(t)^2`. During depletion with
`b(t) = b₀ e^{-t/τ}` the current falls as `b₀^2 e^{-2t/τ}`, with time constant
`τ/2`; during recovery with `b(t) = 1 - e^{-t/τ}` it rises as
`(1 - e^{-t/τ})^2`, an S-shaped curve with zero initial slope and an inflection
point at `t = τ ln 2`. Time is measured from the start of depletion or
recovery, so the kinetic readouts and their conclusions are stated for `t ≥ 0`.

Source: B. H. Falkenburger, J. B. Jensen, B. Hille, "Kinetics of PIP2
metabolism and KCNQ2/3 channel regulation studied with a voltage-sensitive
phosphatase in living cells", Journal of General Physiology 135 (2010),
Results (square law relating current to probe FRET, Fig. 4) and the kinetic
model (KCNQ current `= (KCNQ_PIP_2)^2`),
https://doi.org/10.1085/jgp.200910345 (PMC2812502).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.Biophysics.KCNQSquareLawWanted

/-- Fast-equilibrium bound fraction `b(t) = c(t) / (Kd + c(t))` of a channel
site with dissociation constant `Kd`, where `c` is the free membrane PIP2
density; the setting is `Kd > 0` and `c ≥ 0` (the formula is read with
`x / 0 = 0` outside it). Binding equilibrates fast compared with changes in `c`.
It is `MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill 1 Kd (c t)`, the Hill function with
exponent `1`. -/
noncomputable def boundFraction (Kd : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  c t / (Kd + c t)

/-- `f` has an inflection point at `a` with first and second derivative
functions `f'` and `f''`: `f` and `f'` are everywhere differentiable with those
derivatives, `f'' a = 0`, and `f''` has a strict sign on the whole of each side
of `a`, opposite on the two sides: `0 < f'' x` for all `x < a` and `f'' x < 0`
for all `x > a`, or the reverse. -/
def IsInflectionPoint (f f' f'' : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ x, HasDerivAt f (f' x) x) ∧
  (∀ x, HasDerivAt f' (f'' x) x) ∧
  f'' a = 0 ∧
  (((∀ x, x < a → 0 < f'' x) ∧ ∀ x, a < x → f'' x < 0) ∨
    ((∀ x, x < a → f'' x < 0) ∧ ∀ x, a < x → 0 < f'' x))

/-- **Square-law activation of KCNQ channels by PIP2** (Falkenburger–Jensen–Hille
2010): with `Kd > 0`, a nonnegative free PIP2 density `c`, a positive maximal
current `Imax`, and the square law `I(t) / Imax = b(t)^2` where
`b(t) = c(t) / (Kd + c(t))`, exponential depletion `b(t) = b₀ e^{-t/τ}` for
`t ≥ 0` gives `I(t) / Imax = b₀^2 e^{-2t/τ}` there (decay with time constant
`τ/2`), while recovery `b(t) = 1 - e^{-t/τ}` for `t ≥ 0` gives
`I(t) / Imax = (1 - e^{-t/τ})^2`, with zero initial slope (one-sided derivative
at `0`) and with the recovery curve `(1 - e^{-t/τ})^2` having an inflection
point at `t = τ ln 2`. Time is measured from the start of depletion or
recovery. The hypotheses `0 < Imax` (positive current scale), `0 ≤ c`
(density), `0 ≤ b₀ < 1` (admissible initial bound fraction) and `0 < τ` supply
the source's standard conditions. The source states the square law, the time
constant `τ/2` and the squared recovery `1 - 2e^{-t/τ} + e^{-2t/τ}`, which it
calls S-shaped; the zero initial slope and the inflection point at `τ ln 2`
follow from that formula by one-line calculus.

Source: B. H. Falkenburger, J. B. Jensen, B. Hille, "Kinetics of PIP2
metabolism and KCNQ2/3 channel regulation studied with a voltage-sensitive
phosphatase in living cells", Journal of General Physiology 135 (2010),
https://doi.org/10.1085/jgp.200910345 (PMC2812502). -/
public theorem_wanted squareLaw_kinetics (Kd : ℝ) (hKd : 0 < Kd)
    (c I : ℝ → ℝ) (Imax : ℝ) (hImax : 0 < Imax)
    (hc : ∀ t, 0 ≤ c t)
    (hsq : ∀ t, I t / Imax = (boundFraction Kd c t) ^ 2) :
    (∀ (b₀ τ : ℝ), 0 < τ → 0 ≤ b₀ → b₀ < 1 →
      (∀ t, 0 ≤ t → boundFraction Kd c t = b₀ * Real.exp (-t / τ)) →
      ∀ t, 0 ≤ t → I t / Imax = b₀ ^ 2 * Real.exp (-2 * t / τ)) ∧
    ∀ (τ : ℝ), 0 < τ →
      (∀ t, 0 ≤ t → boundFraction Kd c t = 1 - Real.exp (-t / τ)) →
      (∀ t, 0 ≤ t → I t / Imax = (1 - Real.exp (-t / τ)) ^ 2) ∧
      HasDerivWithinAt (fun t => I t / Imax) 0 (Set.Ici 0) 0 ∧
      ∃ f' f'' : ℝ → ℝ,
        IsInflectionPoint (fun t => (1 - Real.exp (-t / τ)) ^ 2) f' f''
          (τ * Real.log 2)

end WantedExt.Biology.Biophysics.KCNQSquareLawWanted
