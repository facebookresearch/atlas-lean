/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Mechanics.OscillatorResponse

namespace WantedExt.Physics

open PhyslibExt.Mechanics.OscillatorResponse

/-- **Practical resonance frequency and amplitude.** Fix a positive mass `m`, viscous damping
coefficient `c`, stiffness `k` and driving-force amplitude `F₀`. At a driving angular frequency
`ω`, let

`C(ω) = √((steadyStateCos m c k F₀ ω)² + (steadyStateSin m c k F₀ ω)²)`

be the displacement amplitude of the particular steady-state response. The returned predicate
holds of `(ωr, Cr)` exactly when `ωr > 0`, `Cr = C(ωr)`, and `C(ω) ≤ Cr` at every nonnegative
driving frequency `ω`. Thus `ωr` is a positive frequency at which the steady displacement
amplitude is globally maximal on `[0, ∞)`, and `Cr` is that maximal amplitude. A maximum attained
only at zero does not give a practical-resonance pair. The positivity assumptions record the
physical parameter regime of the source; the defining equivalence itself depends only on the
parameter values.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(6th ed., version 6.12, §2.6.2, pp. 113–116)][lebl2026diffyqs]. -/
public def_wanted practicalResonanceFrequencyAndAmplitude
    (m c k F₀ : ℝ) (_hm : 0 < m) (_hc : 0 < c) (_hk : 0 < k) (_hF₀ : 0 < F₀) :
    let C : ℝ → ℝ := fun ω =>
      Real.sqrt ((steadyStateCos m c k F₀ ω) ^ 2 + (steadyStateSin m c k F₀ ω) ^ 2)
    { IsPracticalResonance : ℝ → ℝ → Prop //
      ∀ ωr Cr, IsPracticalResonance ωr Cr ↔
        0 < ωr ∧ Cr = C ωr ∧ ∀ ω, 0 ≤ ω → C ω ≤ Cr }

end WantedExt.Physics
