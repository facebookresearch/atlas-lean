/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt

/-!
# Square-root law for the fluid TCP Reno equilibrium
-/

/-- **Square-root law for TCP Reno.** With constant round-trip time `R > 0` and constant
packet loss probability `0 < q < 1`, the unique positive equilibrium sending rate is
`√2 / (R * √q)` for the small-loss fluid equation, and `√(2 * (1 - q)) / (R * √q)`
for the exact fluid equation. An equilibrium is a zero of the corresponding right-hand
side. The sending rate is the congestion window divided by the round-trip time.

Source: F. P. Kelly, *Mathematical Modelling of the Internet*, in *Mathematics Unlimited —
2001 and Beyond*, Springer (2001), pp. 685–702,
[doi:10.1007/978-3-642-56478-9_35](https://doi.org/10.1007/978-3-642-56478-9_35),
§4, equation (10) with `m = 1` and equations (13)–(15). -/
public theorem_wanted tcp_reno_unique_positive_equilibrium (R q : ℝ)
    (hR : 0 < R) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    let xSmall := Real.sqrt 2 / (R * Real.sqrt q)
    let xExact := Real.sqrt (2 * (1 - q)) / (R * Real.sqrt q)
    (0 < xSmall ∧
      1 / R ^ 2 - (1 / 2) * xSmall ^ 2 * q = 0 ∧
      ∀ x : ℝ, 0 < x → 1 / R ^ 2 - (1 / 2) * x ^ 2 * q = 0 → x = xSmall) ∧
    (0 < xExact ∧
      (1 - q) / R ^ 2 - (1 / 2) * xExact ^ 2 * q = 0 ∧
      ∀ x : ℝ, 0 < x → (1 - q) / R ^ 2 - (1 / 2) * x ^ 2 * q = 0 → x = xExact)
