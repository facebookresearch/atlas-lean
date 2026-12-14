/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhyslibExt.Mechanics.OscillatorResponse

/-!
# Frequency derivative of the steady displacement amplitude

For the driven oscillator `m x'' + c x' + k x = F₀ cos (ω t)`, the amplitude of the steady
response, as a function of the driving frequency `ω`, and its derivative in `ω`.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (§2.6.2, pp. 113–116)][lebl2026diffyqs]
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Physics.PracticalResonance

open PhyslibExt.Mechanics.OscillatorResponse

/-- **Steady displacement amplitude.** For real `m`, `c`, `k`, `F₀` and a driving angular frequency
`ω`, the amplitude `√(A² + B²)` of the particular steady response `A cos (ω t) + B sin (ω t)` of
`m x'' + c x' + k x = F₀ cos (ω t)`, with `A = steadyStateCos m c k F₀ ω` and
`B = steadyStateSin m c k F₀ ω`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§2.6.2, the particular solution and its amplitude `C = √(A² + B²)`, p. 114)][lebl2026diffyqs]. -/
noncomputable def steadyAmplitude (m c k F₀ ω : ℝ) : ℝ :=
  Real.sqrt (steadyStateCos m c k F₀ ω ^ 2 + steadyStateSin m c k F₀ ω ^ 2)

/-- **Frequency derivative of the steady displacement amplitude.** Let `m, c, k, F₀ > 0`, and write
`p = c / (2 m)` (`atlasDamping`) and `ω₀ = √(k / m)` (`atlasNaturalFrequency`). On the amplitude
curve `ω ↦ C(ω) = steadyAmplitude m c k F₀ ω` for `ω ≥ 0`, with the derivative at `0` taken from
the right,
`C'(ω) = -2 F₀ ω (2 p² + ω² - ω₀²) / (m ((2 p ω)² + (ω₀² - ω²)²) ^ (3 / 2))`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§2.6.2, equation (2.8) and the parameters `p` and `ω₀`, p. 113; the amplitude, p. 114; the
derivative `C'(ω)`, p. 116)][lebl2026diffyqs]. -/
public theorem_wanted hasDerivWithinAt_steadyAmplitude {m c k F₀ : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hk : 0 < k) (hF₀ : 0 < F₀) {ω : ℝ} (hω : 0 ≤ ω) :
    HasDerivWithinAt (fun Ω => steadyAmplitude m c k F₀ Ω)
      (-2 * F₀ * ω * (2 * atlasDamping m c ^ 2 + ω ^ 2 - atlasNaturalFrequency m k ^ 2) /
        (m * ((2 * atlasDamping m c * ω) ^ 2 + (atlasNaturalFrequency m k ^ 2 - ω ^ 2) ^ 2) ^
          (3 / 2 : ℝ)))
      (Set.Ici 0) ω

end WantedExt.Physics.PracticalResonance
