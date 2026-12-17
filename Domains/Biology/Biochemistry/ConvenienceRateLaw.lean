/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-! # Convenience rate law for reversible enzymatic reactions

The convenience rate law `WantedExt.Biology.ConvenienceRateLawWanted.convenience_rate_law` and its
activator prefactor `WantedExt.Biology.ConvenienceRateLawWanted.activationFactor`, bundled with the
rate formula. The declarations keep the full names under which they were stated with the wanted
definition, so their pages stay linked.
-/

@[expose] public section

namespace WantedExt.Biology.ConvenienceRateLawWanted

open scoped BigOperators

/-- Activator prefactor of convenience kinetics, for an activator at concentration `d`
with activation constant `K`: `d / (K + d)` when `alternative = false` (the saturating
form) and `1 + d / K` when `alternative = true` (the alternative form). Lean's
`x / 0 = 0` convention gives `d / (K + d) = 0` when `K + d = 0`.

Source: W. Liebermeister and E. Klipp, "Bringing metabolic networks to life:
convenience rate law and thermodynamic constraints", Theoretical Biology and Medical
Modelling 3 (2006), 41, Results, "The convenience kinetics", Eq. (4),
https://doi.org/10.1186/1742-4682-3-41. -/
noncomputable def activationFactor (alternative : Bool) (d K : ℝ) : ℝ :=
  if alternative then 1 + d / K else d / (K + d)

/-- The convenience rate law for a reversible reaction with finitely many substrates,
products, activators and inhibitors. Stoichiometric coefficients are positive integers;
concentrations and enzyme abundance are nonnegative; turnover rates and Michaelis,
activation and inhibition constants are positive. `aNorm` and `bNorm` are concentrations
normalized by their respective Michaelis constants.

The denominator enumerates enzyme–reactant complexes through inclusive geometric sums;
subtracting one counts the unbound enzyme only once. Each activator uses the saturating
prefactor or its alternative, as selected by `alternative`. Each inhibitor contributes
`K / (K + d)`. Empty modifier collections contribute one.

With `nA = nB = 1`, `α = β = fun _ => 1` and `nAct = nInh = 0`, the specified rate
is the reversible Michaelis–Menten expression
`E * (kPlus * (a 0 / Ka 0) - kMinus * (b 0 / Kb 0)) /
  (1 + a 0 / Ka 0 + b 0 / Kb 0)`.

Source: W. Liebermeister and E. Klipp, "Bringing metabolic networks to life:
convenience rate law and thermodynamic constraints", Theoretical Biology and Medical
Modelling 3 (2006), 41, Background, Eq. (1); Results, "The convenience kinetics",
Eqs. (2)–(5), https://doi.org/10.1186/1742-4682-3-41. -/
@[nolint unusedArguments defsWithUnderscore]
noncomputable def convenience_rate_law
    (nA nB nAct nInh : ℕ)
    (α : Fin nA → ℕ) (β : Fin nB → ℕ)
    (a Ka : Fin nA → ℝ) (b Kb : Fin nB → ℝ)
    (E kPlus kMinus : ℝ)
    (dAct KAct : Fin nAct → ℝ) (alternative : Fin nAct → Bool)
    (dInh KInh : Fin nInh → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hE : 0 ≤ E)
    (hkPlus : 0 < kPlus) (hkMinus : 0 < kMinus)
    (hKa : ∀ i, 0 < Ka i) (hKb : ∀ j, 0 < Kb j)
    (hdAct : ∀ i, 0 ≤ dAct i) (hKAct : ∀ i, 0 < KAct i)
    (hdInh : ∀ i, 0 ≤ dInh i) (hKInh : ∀ i, 0 < KInh i) :
    let aNorm := fun i => a i / Ka i
    let bNorm := fun j => b j / Kb j
    {v : ℝ //
      v = E * (kPlus * (∏ i, aNorm i ^ α i) - kMinus * (∏ j, bNorm j ^ β j)) /
          ((∏ i, ∑ m ∈ Finset.range (α i + 1), aNorm i ^ m) +
            (∏ j, ∑ m ∈ Finset.range (β j + 1), bNorm j ^ m) - 1) *
        (∏ i, activationFactor (alternative i) (dAct i) (KAct i)) *
        (∏ i, KInh i / (KInh i + dInh i))} :=
  ⟨_, rfl⟩

end WantedExt.Biology.ConvenienceRateLawWanted
