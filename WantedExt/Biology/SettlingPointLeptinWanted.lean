/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Settling-point model of leptin-regulated energy balance

Source: J. Tam, D. Fukumura and R. K. Jain, "A Mathematical Model of Murine Metabolic
Regulation by Leptin: Energy Balance and Defense of a Stable Body Weight", Cell Metabolism
9(1) (2009), 52–63, https://doi.org/10.1016/j.cmet.2008.11.005.
The accepted manuscript, https://pmc.ncbi.nlm.nih.gov/articles/PMC2643084/, Methods,
"Leptin production and transport", Equations 1–2, and "Settling point model", Equations 3–7,
supplies the formulas and constant fat-free mass; "Set-point model" supplies the comparison.
-/

@[expose] public section

namespace WantedExt.Biology.SettlingPointLeptinWanted

/-- Positive, time-independent parameters, including blood volume and fat-free mass. -/
structure Params where
  Vb : ℝ
  R_syn : ℝ
  GFR : ℝ
  RC : ℝ
  ρ_food : ℝ
  ρ_fat : ℝ
  FFM : ℝ
  k1 : ℝ
  k2 : ℝ
  k3 : ℝ
  k4 : ℝ
  k5 : ℝ
  k6 : ℝ
  k7 : ℝ
  k8 : ℝ
  Vb_pos : 0 < Vb
  R_syn_pos : 0 < R_syn
  GFR_pos : 0 < GFR
  RC_pos : 0 < RC
  ρ_food_pos : 0 < ρ_food
  ρ_fat_pos : 0 < ρ_fat
  FFM_pos : 0 < FFM
  k1_pos : 0 < k1
  k2_pos : 0 < k2
  k3_pos : 0 < k3
  k4_pos : 0 < k4
  k5_pos : 0 < k5
  k6_pos : 0 < k6
  k7_pos : 0 < k7
  k8_pos : 0 < k8

/-- Response functions and exact trajectory predicates for the settling-point model.
`E` and `Lp` are the only evolving quantities. Solution intervals lie in `[0, ∞)` and have
left endpoint `0`. Derivatives are taken within the solution interval and are one-sided at `0`.
Maximality forbids a larger admissible forward interval agreeing with the original solution. -/
structure Model (p : Params) where
  fatMass : ℝ → ℝ
  bodyMass : ℝ → ℝ
  brainLeptin : ℝ → ℝ
  foodIntake : ℝ → ℝ
  energyIntake : ℝ → ℝ
  energyExpenditure : ℝ → ℝ → ℝ
  fatMass_spec : ∀ E : ℝ, fatMass E = E / p.ρ_fat
  bodyMass_spec : ∀ E : ℝ, bodyMass E = fatMass E + p.FFM
  brainLeptin_spec : ∀ Lp : ℝ,
    brainLeptin Lp = p.k1 * (Lp / (p.k2 + Lp)) + p.k3 * Lp
  foodIntake_spec : ∀ Lp : ℝ,
    foodIntake Lp = p.k4 * (1 - brainLeptin Lp / (p.k5 + brainLeptin Lp))
  energyIntake_spec : ∀ Lp : ℝ, energyIntake Lp = p.ρ_food * foodIntake Lp
  energyExpenditure_spec : ∀ E Lp : ℝ,
    energyExpenditure E Lp =
      p.k6 * bodyMass E * (1 + p.k7 * (brainLeptin Lp / (p.k8 + brainLeptin Lp)))
  foodIntake_without_leptin : foodIntake 0 = p.k4
  energyExpenditure_without_leptin : ∀ E : ℝ,
    energyExpenditure E 0 = p.k6 * bodyMass E
  admissible : Set ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  admissible_spec : ∀ (I : Set ℝ) (E Lp : ℝ → ℝ),
    admissible I E Lp ↔
      Set.OrdConnected I ∧ I ⊆ Set.Ici 0 ∧ (0 : ℝ) ∈ I ∧ 0 < E 0 ∧ 0 ≤ Lp 0 ∧
        ∀ t ∈ I, 0 < E t ∧ 0 ≤ Lp t ∧
          HasDerivWithinAt (fun s => p.Vb * Lp s)
            (fatMass (E t) * p.R_syn - p.GFR * p.RC * Lp t) I t ∧
          HasDerivWithinAt E (energyIntake (Lp t) - energyExpenditure (E t) (Lp t)) I t
  maximalSolution : Set ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  maximalSolution_spec : ∀ (I : Set ℝ) (E Lp : ℝ → ℝ),
    maximalSolution I E Lp ↔ admissible I E Lp ∧
      ∀ (J : Set ℝ) (E' Lp' : ℝ → ℝ), I ⊆ J →
        Set.EqOn E' E I → Set.EqOn Lp' Lp I → admissible J E' Lp' → J = I
  steadyState : ℝ → ℝ → Prop
  steadyState_spec : ∀ E Lp : ℝ,
    steadyState E Lp ↔ 0 < E ∧ 0 ≤ Lp ∧
      fatMass E * p.R_syn - p.GFR * p.RC * Lp = 0 ∧
      energyIntake Lp = energyExpenditure E Lp

/-- Assemble the settling-point model: fat secretes plasma leptin, brain leptin suppresses
food intake and raises expenditure through saturating responses, and fat energy closes the
feedback loop. Solutions begin at the left endpoint `0` with positive fat energy and
nonnegative plasma leptin and are considered on their maximal admissible forward time
interval in `[0, ∞)`. Derivatives are taken within that interval and are one-sided at `0`.
A steady state balances energy intake and expenditure without an explicit set point.
No steady-state existence or convergence is requested.

Source: Tam, Fukumura and Jain (2009), https://doi.org/10.1016/j.cmet.2008.11.005;
accepted manuscript, Methods, "Leptin production and transport", Equations 1–2,
"Settling point model", Equations 3–7 and constant fat-free mass, and "Set-point model". -/
def_wanted settling_point_model (p : Params) : Model p

end WantedExt.Biology.SettlingPointLeptinWanted
