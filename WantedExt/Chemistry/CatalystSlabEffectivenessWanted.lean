/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Transport.CatalystSlab
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Chemistry.Transport

open Filter Set
open scoped Topology

/-- **Internal effectiveness factor of a first-order catalyst slab.** For positive diffusivity
`D`, reaction constant `k`, half-thickness `L`, and surface concentration `cs`, a solution of the
boundary-value problem in `firstOrderReactionDiffusion_slab_iff` has Thiele modulus
`Φ = L * sqrt (k / D) > 0`. Its mean reaction rate, normalized at `cs`, is
`η = (1 / L) * ∫ x in 0..L, k * c x / (k * cs) = tanh Φ / Φ`. The same factor is
`D * c' L / (k * L * cs)`, with total reaction rate equal to surface flux. The named derivative
`c'` and the steady balance use derivatives within the closed interval, including its endpoints.

For every positive modulus, `0 < g Φ < 1`, where `g Φ = tanh Φ / Φ`. At infinity,
`Φ * g Φ` tends to one and `g Φ` is asymptotic to `1 / Φ`. At zero, `g` has right limit one;
setting its value there to one gives a continuous extension. This rate-limited limit does not
evaluate the defining reaction-rate ratio at `k = 0`, where it is `0 / 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, §7.4.2:
Equation 7.34 with `q = 0` and boundary conditions (pp. 370–371), Equations 7.36–7.37 (p. 371),
Table 7.3 and Equation 7.40 (p. 372); Thiele modulus, Equation 7.18.
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/ -/
theorem_wanted effectivenessFactor_slab {D k L cs : ℝ} {c c' : ℝ → ℝ}
    (hD : 0 < D) (hk : 0 < k) (hL : 0 < L) (hcs : 0 < cs)
    (hc : ∀ x ∈ Icc 0 L, HasDerivWithinAt c (c' x) (Icc 0 L) x)
    (hc' : ∀ x ∈ Icc 0 L, HasDerivWithinAt c' (k * c x / D) (Icc 0 L) x)
    (hmid : c' 0 = 0) (hsurf : c L = cs) :
    let Φ := L * Real.sqrt (k / D)
    let η := (1 / L) * ∫ x in 0..L, k * c x / (k * cs)
    let g := fun φ : ℝ ↦ Real.tanh φ / φ
    let g₀ := fun φ : ℝ ↦ if φ = 0 then 1 else g φ
    0 < Φ ∧
      η = g Φ ∧
      η = D * c' L / (k * L * cs) ∧
      (∫ x in 0..L, k * c x) = D * c' L ∧
      (∀ φ : ℝ, 0 < φ → 0 < g φ ∧ g φ < 1) ∧
      Tendsto (fun φ ↦ φ * g φ) atTop (𝓝 1) ∧
      Asymptotics.IsEquivalent atTop g (fun φ ↦ 1 / φ) ∧
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Continuous g₀ ∧ g₀ 0 = 1

end Chemistry.Transport
