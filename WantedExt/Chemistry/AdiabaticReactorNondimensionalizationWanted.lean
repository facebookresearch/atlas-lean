/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhyslibExt.Chemistry.AdiabaticReactor
public import PhyslibExt.Chemistry.ReactingTransportPorts

namespace WantedExt.Chemistry

open Chemistry.ReactingTransportPorts

/-- Nondimensionalization of a constant-volume, constant-pressure adiabatic stirred-tank
reactor with one first-order Arrhenius reaction, constant volumetric heat capacity `ρcp`,
and temperature-independent reaction enthalpy `ΔH ≤ 0`. The dilution rate is `D = Q / V`.
The dimensional field uses zero cooling and the feed concentration and temperature `Cin`, `Tin`.

With `τ = D * t`, `c τ = C (τ / D) / Cin` and `θ τ = T (τ / D) / Tin`, the parameters
`a = log (k₀ / D)`, `b = Eₐ / (R * Tin)` and `β = -ΔH * Cin / (ρcp * Tin)` satisfy
`b > 0`, `β ≥ 0`. Positive-temperature solutions correspond in both directions on `I` and
its image under `t ↦ D * t`; positive-temperature equilibria and physical initial data
correspond under the same concentration and temperature scaling. Derivatives are taken
within the respective intervals, including their endpoints. The dimensionless balances are
those of `Chemistry.AdiabaticReactor.steady_states_and_energy_invariant`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, seventh paperback printing (November 2026), Nob Hill Publishing, §6.3,
Eqs. 6.30–6.32, pp. 284–285, and §6.3.1, the material balance before Eq. 6.37 and the
energy balance with zero heat transfer, pp. 288–289.
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/ -/
public theorem_wanted adiabatic_reactor_nondimensionalization
    (D Cin Tin k₀ Eₐ R ρcp ΔH : ℝ)
    (hD : 0 < D) (hCin : 0 < Cin) (hTin : 0 < Tin) (hk₀ : 0 < k₀)
    (hEₐ : 0 < Eₐ) (hR : 0 < R) (hρcp : 0 < ρcp) (hΔH : ΔH ≤ 0)
    (I : Set ℝ) (hI : I.OrdConnected) (C T : ℝ → ℝ) :
    let a := Real.log (k₀ / D)
    let b := Eₐ / (R * Tin)
    let β := -ΔH * Cin / (ρcp * Tin)
    let κ := arrheniusRateConstant k₀ (Eₐ / R)
    let F := cstrField D (-ΔH / ρcp) 0 Cin Tin Tin κ
    let J := (fun t : ℝ => D * t) '' I
    let c := fun τ : ℝ => C (τ / D) / Cin
    let θ := fun τ : ℝ => T (τ / D) / Tin
    (0 < b ∧ 0 ≤ β) ∧
    ((∀ t ∈ I, 0 < T t ∧
        HasDerivWithinAt C (F (C t, T t)).1 I t ∧
        HasDerivWithinAt T (F (C t, T t)).2 I t) ↔
      (∀ τ ∈ J, 0 < θ τ ∧
        HasDerivWithinAt c (1 - c τ - Real.exp (a - b / θ τ) * c τ) J τ ∧
        HasDerivWithinAt θ
          (1 - θ τ + β * Real.exp (a - b / θ τ) * c τ) J τ)) ∧
    (∀ Ce Te : ℝ,
      (0 < Te ∧ F (Ce, Te) = (0, 0)) ↔
      (0 < Te / Tin ∧
        1 - Ce / Cin - Real.exp (a - b / (Te / Tin)) * (Ce / Cin) = 0 ∧
        1 - Te / Tin + β * Real.exp (a - b / (Te / Tin)) * (Ce / Cin) = 0)) ∧
    (C 0 ∈ Set.Icc 0 Cin ∧ 0 < T 0 → c 0 ∈ Set.Icc 0 1 ∧ 0 < θ 0)

end WantedExt.Chemistry
