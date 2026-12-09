/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Economics.EfficientRoundaboutEconomyWanted

noncomputable def output (a α L X : ℝ) : ℝ :=
  a * X ^ (1 - α) * L ^ α

noncomputable def consumption (a α L X : ℝ) : ℝ :=
  output a α L X - X

noncomputable def efficientTFP (a α : ℝ) : ℝ :=
  α * (1 - α) ^ ((1 - α) / α) * a ^ (1 / α)

def IsEfficient (a α L X : ℝ) : Prop :=
  0 ≤ X ∧ ∀ X' : ℝ, 0 ≤ X' → consumption a α L X' ≤ consumption a α L X

/-- **TFP of the efficient roundabout economy.**
A single sector produces `Y = a * X ^ (1 - α) * L ^ α` from intermediate goods `X`
and labor `L > 0`, with `a > 0` and `α ∈ (0, 1)`; output is either consumed or used
as the intermediate good, `C + X = Y`, with labor fixed. The efficient allocation
maximizes `C` over `X ≥ 0`. It is unique, with intermediate share `X = (1 - α) * Y`
and consumption share `C = α * Y`. Its TFP is
`A = C / L = α * (1 - α) ^ ((1 - α) / α) * a ^ (1 / α)`, so the log-log derivative
with respect to `a` is `1 / α`: for `g(u) = log A(e ^ u)`, `g'(u) = 1 / α` for all `u`.

Real powers are `Real.rpow` (`x ^ y` for `x y : ℝ`). Efficiency is the global maximum
of `C(X) = Y(X) - X` over `X ≥ 0`.

Source: S. Bigio and J. La'O, "Distortions in production networks",
The Quarterly Journal of Economics 135(4):2187–2253, 2020,
https://doi.org/10.1093/qje/qjaa018: Section 6.4, the efficient roundabout economy,
equations (30)–(31), after Basu (1995) and Jones (2011, 2013). Locators are to the
working paper of April 22, 2020, with page numbers as printed. Page 34. -/
theorem_wanted efficientRoundaboutEconomy_tfp
    (a α L : ℝ) (ha : 0 < a) (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 < L) :
    (∃! X, IsEfficient a α L X) ∧
    (∀ X Y C : ℝ, Y = output a α L X → C + X = Y → IsEfficient a α L X →
      X = (1 - α) * Y ∧ C = α * Y ∧ C / L = efficientTFP a α) ∧
    ∀ u : ℝ, deriv (fun u => Real.log (efficientTFP (Real.exp u) α)) u = 1 / α

end WantedExt.Economics.EfficientRoundaboutEconomyWanted
