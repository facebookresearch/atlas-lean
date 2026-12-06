/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Physisorption.BetIsotherm

/-! # The Brunauer–Emmett–Teller adsorption isotherm -/

namespace WantedExt.Chemistry

open Domains.Chemistry.Physisorption.BetIsotherm

/-- At a fixed temperature with saturation vapour pressure `p₀ > 0`, let `x = p / p₀`
lie in `[0, 1)`. For specific monolayer capacity `nₘ > 0` (amount per unit adsorbent mass)
and BET constant `C > 0`, the BET model gives the specific amount adsorbed
`n = nₘ * C * x / ((1 - x) * (1 - x + C * x))`, equivalently
`n / nₘ = C * x / ((1 - x) * (1 - x + C * x))`.
The uptake is the existing `betUptake` model evaluated at relative pressure `p / p₀`.

Sources: E. Bell, D. Morris, M. A. Sadeghi and J. Gostick, "BEaTmap: Simplified Rigorous
BET Analysis of Isothermal Adsorption Data", Journal of Open Research Software (2024),
Eq. (1), https://doi.org/10.5334/jors.403; M. Thommes et al., "Physisorption of gases,
with special reference to the evaluation of surface area and pore size distribution
(IUPAC Technical Report)", Pure and Applied Chemistry 87 (2015), 1051–1069,
Section 5.1.1, Eq. (4), https://doi.org/10.1515/pac-2014-1117. -/
public theorem_wanted bet_isotherm (p p₀ x nₘ C : ℝ) (hp₀ : 0 < p₀)
    (hx : x = p / p₀) (hx_range : x ∈ Set.Ico 0 1) (hnₘ : 0 < nₘ) (hC : 0 < C) :
    let n := betUptake nₘ C (p / p₀)
    n = nₘ * C * x / ((1 - x) * (1 - x + C * x)) ∧
      n / nₘ = C * x / ((1 - x) * (1 - x + C * x))

end WantedExt.Chemistry
