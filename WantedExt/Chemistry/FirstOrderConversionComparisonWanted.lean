/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.PlugFlow
public import PhyslibExt.Chemistry.Kinetics.RateLaws
public import PhyslibExt.Engineering.Process.CSTR

@[expose] public section

namespace Chemistry.FirstOrderConversionComparisonWanted

/-- **First-order conversion: plug flow versus a stirred tank.** For an irreversible
first-order reaction in a constant-density liquid, let the rate constant be nonnegative,
the feed concentration, reactor volume and constant volumetric flow be positive, and
`τ = V_R / Q_f` be the common residence time. The hypothesis `hc` is the volume-coordinate
plug-flow balance from `Chemistry.PlugFlow.batch_in_residence_time`, with production law
`fun a ↦ -k * a`. The outlet is the endpoint of `Chemistry.Kinetics.firstOrderSol`, the
batch solution characterized by `Chemistry.Kinetics.firstOrderSol_unique`.

With conversion defined as `1 - c_A / c_Af` and the stirred-tank concentration given by
`Engineering.Process.CSTR.steady`, the conversions are `1 - exp (-k * τ)` and
`k * τ / (1 + k * τ)`. For every nonnegative Damköhler number, the former expression is
at least the latter, with equality exactly at zero. Thus plug flow has at least the
stirred tank's conversion at the same residence time, strictly more when `k * τ > 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, seventh printing (November 2026), §4.7, pp. 156–159, especially Example 4.8,
p. 159. https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/. -/
public theorem_wanted firstOrder_conversion_comparison
    (k c_Af V_R Q_f : ℝ) (hk : 0 ≤ k) (hfeed : 0 < c_Af)
    (hV : 0 < V_R) (hQ : 0 < Q_f) (c : ℝ → ℝ) (hc0 : c 0 = c_Af)
    (hc : ∀ v ∈ Set.Icc 0 V_R,
      HasDerivWithinAt c (Q_f⁻¹ • (-k * c v)) (Set.Icc 0 V_R) v) :
    let τ := V_R / Q_f
    let Da := k * τ
    let xPFR := 1 - c V_R / c_Af
    let xCSTR := 1 - Engineering.Process.CSTR.steady V_R Q_f k c_Af / c_Af
    c V_R = Chemistry.Kinetics.firstOrderSol c_Af k τ ∧
    xPFR = 1 - Real.exp (-Da) ∧
    xCSTR = Da / (1 + Da) ∧
    (∀ d : ℝ, 0 ≤ d →
      d / (1 + d) ≤ 1 - Real.exp (-d) ∧
      (1 - Real.exp (-d) = d / (1 + d) ↔ d = 0)) ∧
    xCSTR ≤ xPFR ∧
    (xPFR = xCSTR ↔ Da = 0) ∧
    (0 < Da → xCSTR < xPFR)

end Chemistry.FirstOrderConversionComparisonWanted
