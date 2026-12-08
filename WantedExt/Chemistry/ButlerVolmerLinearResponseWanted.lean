/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Kinetics.ButlerVolmer
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Taylor

/-! # Linear response of the Butler–Volmer current -/

namespace WantedExt.Chemistry

open Asymptotics Filter Topology Domains.Chemistry.Kinetics.ButlerVolmer

/-- At fixed surface composition, let `j₀ > 0` be the exchange current density, let
`αₐ, α_c > 0` be the anodic and cathodic transfer coefficients, let the electron count
`n : ℕ` satisfy `n ≥ 1`, and let the absolute temperature `T > 0`. The Faraday constant
`F` and gas constant `R` are explicitly assumed positive. Put `f = F / (R * T)` and let
`j` be the oxidation-positive Butler–Volmer net current density as a function of overpotential.

The area-specific charge-transfer resistance `R_ct = R * T / (n * F * j₀ * (αₐ + α_c))`
is positive, and `j'(0) = j₀ * n * f * (αₐ + α_c) = 1 / R_ct`. Moreover,
`j(η) = η / R_ct + O(η ^ 2)` as `η → 0` from either side. If `αₐ + α_c = 1`, then
`R_ct = R * T / (n * F * j₀)`. With SI-valued parameters, `R_ct` has units `Ω m²`;
the statement uses real numerical values rather than a type of physical quantities.

Source: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare,
Spring 2014, Lecture 13, §3A (linearized Butler–Volmer current and activation resistance).
[Lecture notes](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec13.pdf),
[course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/).
Bazant treats total current with complementary coefficients `αₐ = 1 − α` and `α_c = α`.
The source does not prove the independent-coefficient current-density statement or its
two-sided `O(η²)` remainder in this form. -/
public theorem_wanted butlerVolmer_linear_response {j₀ αₐ α_c F R T : ℝ} {n : ℕ}
    (hj : 0 < j₀) (ha : 0 < αₐ) (hc : 0 < α_c) (hn : 1 ≤ n)
    (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) :
    let f : ℝ := F / (R * T)
    let j : ℝ → ℝ := netCurrentDensity j₀ αₐ α_c (n : ℝ) f
    let R_ct : ℝ := R * T / ((n : ℝ) * F * j₀ * (αₐ + α_c))
    deriv j 0 = j₀ * (n : ℝ) * f * (αₐ + α_c) ∧
    j₀ * (n : ℝ) * f * (αₐ + α_c) = 1 / R_ct ∧
    0 < R_ct ∧
    ((fun η : ℝ => j η - η / R_ct) =O[𝓝 0] (fun η : ℝ => η ^ 2)) ∧
    (αₐ + α_c = 1 → R_ct = R * T / ((n : ℝ) * F * j₀))

end WantedExt.Chemistry
