/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.BiphasicTissueHomeostasisWanted

/-- **Net growth rate.** Net growth is proliferation minus removal. -/
noncomputable def netGrowth (proliferation removal : ℝ → ℝ) (y : ℝ) : ℝ :=
  proliferation y - removal y

/-- **Monophasic rates of Figure 1.** Monophasic proliferation and removal rates in Figure 1. -/
noncomputable def monophasicRates : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun y => y / 10, fun _ => 0.5)

/-- **Biphasic rates of Figure 1.** Biphasic proliferation and removal rates in Figure 1, used for
positive inputs. -/
noncomputable def biphasicRates : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun y => 4.8 / (1 + (7 / y) ^ 5), fun y => 6 / (1 + (8 / y) ^ 5) + 0.1)

/-- **Parameters of the Figure 1 simulations.** The constants `(M, μ)` used for both Figure 1
simulations. -/
def figureOneParameters : ℝ × ℝ :=
  (25, 0.25)

/-- The tissue-homeostasis circuit and its sensing-mutant extension, specified by their
admissible solution predicates. For proliferation and removal rates `proliferation`, `removal` and
positive constants `M`, `μ`, the wild type obeys `Z' = Z * λ(y)` and
`y' = μ * (M - Z * y)`, where `λ = netGrowth proliferation removal`. A sensing mutant with `k > 0`
obeys `Zmut' = Zmut * λ(k * y)` and shares the input equation
`y' = μ * (M - (Z + Zmut) * y)` with the wild type.

Solutions are specified on finite forward intervals `[0, T]`, with derivatives taken within
that interval. Cell masses are nonnegative and the input is positive, including initially;
the mutant's nonnegative initial mass encodes that it is a second cell population. This is
a definition of admissible trajectories, with no assertion of existence or stability.
The Figure 1 instances use `monophasicRates` or `biphasicRates` and `figureOneParameters`.

Source: O. Karin and U. Alon, "Biphasic response as a mechanism against mutant takeover in
tissue homeostasis circuits", Molecular Systems Biology 13(6) (2017), Figure 1 and Materials
and Methods, "Circuits with monophasic and biphasic control", Eqs. (5)–(12), and "Mutant
invasion simulation", Eqs. (13)–(14). https://doi.org/10.15252/msb.20177599 -/
def_wanted tissueHomeostasisCircuit (proliferation removal : ℝ → ℝ) (M μ : ℝ)
    (hM : 0 < M) (hμ : 0 < μ) :
    { model : (ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop) ×
        (ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) //
      (∀ (T : ℝ) (Z y : ℝ → ℝ), model.1 T Z y ↔
        0 < T ∧ 0 ≤ Z 0 ∧ 0 < y 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          0 ≤ Z t ∧ 0 < y t ∧
          HasDerivWithinAt Z (Z t * netGrowth proliferation removal (y t)) (Set.Icc 0 T) t ∧
          HasDerivWithinAt y (μ * (M - Z t * y t)) (Set.Icc 0 T) t) ∧
      (∀ (k T : ℝ) (Z Zmut y : ℝ → ℝ), model.2 k T Z Zmut y ↔
        0 < k ∧ 0 < T ∧ 0 ≤ Z 0 ∧ 0 ≤ Zmut 0 ∧ 0 < y 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          0 ≤ Z t ∧ 0 ≤ Zmut t ∧ 0 < y t ∧
          HasDerivWithinAt Z (Z t * netGrowth proliferation removal (y t)) (Set.Icc 0 T) t ∧
          HasDerivWithinAt Zmut (Zmut t * netGrowth proliferation removal (k * y t))
            (Set.Icc 0 T) t ∧
          HasDerivWithinAt y (μ * (M - (Z t + Zmut t) * y t)) (Set.Icc 0 T) t) }

end WantedExt.Biology.BiphasicTissueHomeostasisWanted
