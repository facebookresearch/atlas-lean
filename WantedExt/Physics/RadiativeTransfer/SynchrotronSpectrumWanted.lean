/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Synchrotron power-law spectrum and polarization -/

open Filter Topology Asymptotics MeasureTheory

namespace WantedExt.Physics.RadiativeTransfer

open Real WantedExt.Physics.AstrophysicalFluids

/-- **Synchrotron spectrum and polarization** (Gaussian units). With `K_ν = radBesselK ν`, put
`F(x) = x ∫ₓ^∞ K_{5/3}` and `G(x) = x K_{2/3}(x)`. For an electron of charge `e`, mass `m`,
Lorentz factor `γ` and pitch angle `α` in a field `B`, with critical frequency
`ω_c = (3/2) γ² (eB/mc) sin α`, the orbit-averaged power per unit angular frequency is
`P(ω) = (√3 e³ B sin α / (2π m c²)) F(ω/ω_c)` and its components perpendicular and parallel to
the projected field are `(√3 e³ B sin α / (4π m c²)) (F ± G)(ω/ω_c)` (Westfold); these
single-particle formulas are taken as given here. Then:

* `F(x) ~ (4π/(√3 Γ(1/3))) (x/2)^(1/3)` as `x → 0⁺` and `F(x) ~ (π/2)^(1/2) x^(1/2) e^(-x)` as
  `x → ∞`;
* for `s > -4/3`, `∫₀^∞ xˢ F = (2^(s+1)/(s+2)) Γ(s/2 + 7/3) Γ(s/2 + 2/3)` and
  `∫₀^∞ xˢ G = 2ˢ Γ(s/2 + 4/3) Γ(s/2 + 2/3)`;
* for `N(γ) dγ = Cγ^(-p) dγ` with `p > 1/3` over `0 < γ < ∞`, the total power
  `∫ N(γ) P(ω; γ) dγ` equals `(√3 e³ C B sin α / (2π m c² (p+1))) Γ(p/4 + 19/12)
  Γ(p/4 - 1/12) (m c ω / (3 e B sin α))^(-(p-1)/2)`, a power law `∝ ω^(-(p-1)/2)`;
* the degree of linear polarization `∫N(P_⊥ - P_∥) / ∫N(P_⊥ + P_∥)` is `(p+1)/(p + 7/3)`.

Sources: K. C. Westfold, "The polarization of synchrotron radiation", The Astrophysical Journal
130 (1959), 241; V. L. Ginzburg and S. I. Syrovatskii, "Cosmic magnetic bremsstrahlung
(synchrotron radiation)", Annual Review of Astronomy and Astrophysics 3 (1965), 297;
G. B. Rybicki and A. P. Lightman, *Radiative Processes in Astrophysics*, Wiley (1979),
ISBN 0-471-82759-2, Ch. 6. -/
public theorem_wanted synchrotron_power_law_spectrum (e m c B α Cn : ℝ) (he : 0 < e)
    (hm : 0 < m) (hc : 0 < c) (hB : 0 < B) (hα : 0 < α) (hαπ : α < π) (hCn : 0 < Cn) :
    let F : ℝ → ℝ := fun x => x * ∫ ξ in Set.Ioi x, radBesselK (5 / 3) ξ
    let G : ℝ → ℝ := fun x => x * radBesselK (2 / 3) x
    let A : ℝ := Real.sqrt 3 * e ^ 3 * B * Real.sin α / (2 * π * m * c ^ 2)
    let ωc : ℝ → ℝ := fun γ => (3 / 2) * γ ^ 2 * (e * B / (m * c)) * Real.sin α
    let Ptot : ℝ → ℝ → ℝ := fun p ω =>
      ∫ γ in Set.Ioi (0 : ℝ), Cn * γ ^ (-p) * (A * F (ω / ωc γ))
    let Ppol : ℝ → ℝ → ℝ := fun p ω =>
      ∫ γ in Set.Ioi (0 : ℝ), Cn * γ ^ (-p) * (A * G (ω / ωc γ))
    -- asymptotics of `F`
    F ~[𝓝[>] 0] (fun x => 4 * π / (Real.sqrt 3 * Real.Gamma (1 / 3)) * (x / 2) ^ (1 / 3 : ℝ)) ∧
    F ~[atTop] (fun x => (π / 2) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * Real.exp (-x)) ∧
    -- Mellin transforms
    (∀ s : ℝ, -(4 / 3) < s →
      (∫ x in Set.Ioi (0 : ℝ), x ^ s * F x) =
        2 ^ (s + 1) / (s + 2) * Real.Gamma (s / 2 + 7 / 3) * Real.Gamma (s / 2 + 2 / 3) ∧
      (∫ x in Set.Ioi (0 : ℝ), x ^ s * G x) =
        2 ^ s * Real.Gamma (s / 2 + 4 / 3) * Real.Gamma (s / 2 + 2 / 3)) ∧
    -- power-law spectrum and polarization degree
    ∀ p : ℝ, 1 / 3 < p → ∀ ω : ℝ, 0 < ω →
      Ptot p ω = Real.sqrt 3 * e ^ 3 * Cn * B * Real.sin α / (2 * π * m * c ^ 2 * (p + 1)) *
          Real.Gamma (p / 4 + 19 / 12) * Real.Gamma (p / 4 - 1 / 12) *
          (m * c * ω / (3 * e * B * Real.sin α)) ^ (-((p - 1) / 2)) ∧
      Ppol p ω / Ptot p ω = (p + 1) / (p + 7 / 3)

end WantedExt.Physics.RadiativeTransfer
