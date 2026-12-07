/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

namespace WantedExt.Chemistry

/-- For one fixed process activity with nonnegative total emissions `E`, an allocation share
`p` in `[0, 1]` assigns `p * E` to the first useful output and `(1 - p) * E` to the second.
These are allocated totals for the same activity, not emissions per output unit.
The totals sum to `E` for every admissible share. There is an admissible share distinct from
`p` that also conserves `E`, so conservation alone cannot select the share. The case `E = 0`
is included; distinct shares need not give distinct allocated totals.

Source: WRI and WBCSD, *Product Life Cycle Accounting and Reporting Standard* (2011),
§9.2, Tables 9.1–9.2, and Box 9.1, Figures 9.3–9.4, p. 68,
https://ghgprotocol.org/sites/default/files/standards/Product-Life-Cycle-Accounting-Reporting-Standard_041613.pdf.
-/
public theorem_wanted process_emissions_allocation (E p : ℝ) (hE : 0 ≤ E)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let first : ℝ := p * E
    let second : ℝ := (1 - p) * E
    first + second = E ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → q * E + (1 - q) * E = E) ∧
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q ≠ p ∧ q * E + (1 - q) * E = E

end WantedExt.Chemistry
