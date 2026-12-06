/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Kinetics.AutocatalyticReactorComparison
public import PhyslibExt.Chemistry.PlugFlow

/-! # A stirred tank can outperform plug flow for autocatalytic kinetics -/

open Set Domains.Chemistry.Kinetics.AutocatalyticReactorComparison

namespace WantedExt.Chemistry

/-- For the isothermal, constant-density reaction `A + B → 2B`, take rate constant `k = 1`,
feeds `cAf = 99/100`, `cBf = 1/100`, and common residence time `V / Q = 1` with constant `Q > 0`.
Conservation eliminates B as `cB = 1 - cA`. Any plug-flow profile with this feed and the
volume-coordinate balance within `[0, V]` has outlet `99/(99 + exp 1)` and conversion
`(exp 1 - 1)/(exp 1 + 99) < 17/1000`. The stirred-tank balance is equivalent to
`x² - 2*x + 99/100 = 0`; its unique physical root in `[0, 99/100]` is `9/10`, giving
conversion `1/11 > 9/100`, strictly greater than plug flow at the same residence time.

The benchmark is already proved in the imported model by
`stirredTank_outperforms_plugFlow_benchmark`;
this statement reuses that model and makes the quadratic equivalence explicit.
The volume balance uses `Chemistry.PlugFlow.batch_in_residence_time` through
`outlet_eq_of_volume_balance`. Positive volume follows from `Q > 0` and `V / Q = 1`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, §4.3,
Eq. 4.40 (p. 128), and §4.7 (pp. 156–160),
<https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>. The numerical autocatalytic instance
is computed in the ATLAS page “A stirred tank can outperform a plug-flow reactor for
autocatalytic kinetics”. -/
public theorem_wanted stirredTank_outperforms_plugFlow_autocatalytic_benchmark
    {Q V : ℝ} {cA : ℝ → ℝ} (hQ : 0 < Q) (hτ : V / Q = 1) (h0 : cA 0 = 99 / 100)
    (hc : ∀ v ∈ Icc 0 V, HasDerivWithinAt cA (Q⁻¹ • (-cA v * (1 - cA v))) (Icc 0 V) v) :
    cA V = pfrOutletA 1 (99 / 100) (1 / 100) 1 ∧
    cA V = 99 / (99 + Real.exp 1) ∧
    1 - cA V / (99 / 100) = pfrConversion 1 (99 / 100) (1 / 100) 1 ∧
    pfrConversion 1 (99 / 100) (1 / 100) 1 = (Real.exp 1 - 1) / (Real.exp 1 + 99) ∧
    pfrConversion 1 (99 / 100) (1 / 100) 1 < 17 / 1000 ∧
    (∀ x : ℝ, 99 / 100 - x = x * (1 - x) ↔ x ^ 2 - 2 * x + 99 / 100 = 0) ∧
    (∀ x : ℝ, (x ∈ Icc 0 (99 / 100) ∧ x ^ 2 - 2 * x + 99 / 100 = 0) ↔
      x = cstrOutletA 1 (99 / 100) (1 / 100) 1) ∧
    cstrOutletA 1 (99 / 100) (1 / 100) 1 = 9 / 10 ∧
    cstrConversion 1 (99 / 100) (1 / 100) 1 = 1 / 11 ∧
    9 / 100 < cstrConversion 1 (99 / 100) (1 / 100) 1 ∧
    1 - cA V / (99 / 100) < cstrConversion 1 (99 / 100) (1 / 100) 1

end WantedExt.Chemistry
