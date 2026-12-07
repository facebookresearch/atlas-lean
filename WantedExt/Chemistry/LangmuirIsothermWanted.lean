/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Adsorption.LangmuirIsotherm

/-! # The Langmuir isotherm -/

open Asymptotics Filter Topology
open Domains.Chemistry.Adsorption.LangmuirIsotherm

namespace WantedExt.Chemistry

/-- At fixed temperature, the Langmuir model describes equilibrium adsorption on identical,
independent, localized sites, each holding at most one molecule, with saturation at complete
occupancy. The affinity `b > 0` has units of inverse pressure and is constant with respect to
coverage; its temperature dependence is represented by choosing `b` at the fixed temperature.
The monolayer capacity is `qₘ > 0`. These physical conditions are model assumptions, not
consequences of the formulas.

For pressure `P ≥ 0`, coverage is `θ(P) = b * P / (1 + b * P)` and loading is
`q(P) = qₘ * θ(P)`. Coverage lies in `[0, 1)`, increases strictly, vanishes at zero pressure,
and tends to one as pressure tends to infinity. Its initial slope is `b`; loading has initial
slope `qₘ * b` and satisfies `q(P) = qₘ * b * P + o(P)` at low pressure. The derivatives and
little-o statement use the existing total real extensions, hence also give the physical
right-hand behavior at zero.

Source: R. Nix, *Surface Science*, LibreTexts Chemistry (Queen Mary, University of London),
Section 3.3, “Langmuir Isotherm from a Kinetics Consideration”, Assumptions 1 and 2 and the
Langmuir coverage equation. -/
public theorem_wanted langmuir_isotherm (b qₘ : ℝ) (hb : 0 < b) (hq : 0 < qₘ) :
    (∀ P : ℝ, 0 ≤ P →
      langmuirCoverage b P = b * P / (1 + b * P) ∧
      langmuirLoading qₘ b P = qₘ * langmuirCoverage b P ∧
      langmuirCoverage b P ∈ Set.Ico 0 1) ∧
    StrictMonoOn (langmuirCoverage b) (Set.Ici 0) ∧
    langmuirCoverage b 0 = 0 ∧
    Tendsto (langmuirCoverage b) atTop (𝓝 1) ∧
    HasDerivAt (langmuirCoverage b) b 0 ∧
    HasDerivAt (langmuirLoading qₘ b) (qₘ * b) 0 ∧
    (fun P : ℝ => langmuirLoading qₘ b P - qₘ * b * P) =o[𝓝 0] (fun P : ℝ => P)

end WantedExt.Chemistry
