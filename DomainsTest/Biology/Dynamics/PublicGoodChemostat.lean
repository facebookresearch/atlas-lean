/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PublicGoodChemostat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Tests for the public-good chemostat

Concrete rates: mass-action processing `G(E, S) = 20 E S` (Schuster et al., Fig. 2, `k = 20`),
the uptake function `F(P) = 1 - e^{-P}`, `q = 4/5`, `γ = 1` and constant operating conditions
`D = S⁰ = 1`. They meet every hypothesis of `tendsto_zero_of_cheater_pos`, and the washout
state with a decaying cheater is an explicit solution, so all hypotheses hold at once. The same
is checked for `complex_tendsto_zero_of_cheater_pos` with `k_on = k_off = k_cat = 1`.
-/

noncomputable section

open Filter Set Real
open scoped Topology

namespace DomainsTest.Biology.Dynamics.PublicGoodChemostat

open Domains.Biology.Dynamics.PublicGoodChemostat

/-- Mass-action processing with rate constant `20`. -/
private def G₀ (E S : ℝ) : ℝ := 20 * E * S

/-- A saturating uptake function, continuously differentiable on all of `ℝ`. -/
private def F₀ (P : ℝ) : ℝ := 1 - exp (-P)

private theorem G₀_contDiff : ContDiff ℝ 1 (Function.uncurry G₀) := by
  unfold G₀ Function.uncurry
  fun_prop

private theorem F₀_contDiff : ContDiff ℝ 1 F₀ := by
  unfold F₀
  fun_prop

private theorem F₀_nonneg (P : ℝ) (hP : 0 ≤ P) : 0 ≤ F₀ P := by
  unfold F₀
  linarith [exp_le_one_iff.2 (neg_nonpos.2 hP)]

private theorem F₀_zero : F₀ 0 = 0 := by simp [F₀]

/-! ### The field at a concrete state -/

-- At `(S, P, E, X₁, X₂) = (1, 0, 1/2, 1, 1)`: `S' = 1 (1 - 1) - 20 (1/2) 1 = -10`,
-- `P' = 10 - 2 F(0) - 0 = 10`, `E' = -1/2`, `X₁' = -1` and `X₂' = -1`.
example : field G₀ F₀ (4 / 5) 1 (fun _ => 1) (fun _ => 1) 0 ![1, 0, 1 / 2, 1, 1] =
    ![-10, 10, -1 / 2, -1, -1] := by
  ext i
  fin_cases i <;> simp [field, G₀, F₀] <;> norm_num

/-! ### An explicit solution meeting every hypothesis -/

/-- The washout state with the cheater decaying at the dilution rate. -/
private def washout (t : ℝ) : Fin 5 → ℝ := ![1, 0, 0, 0, 2 * exp (-t)]

private theorem washout_isIntegralCurveOn :
    IsIntegralCurveOn washout (field G₀ F₀ (4 / 5) 1 (fun _ => 1) (fun _ => 1)) (Ici 0) := by
  intro t _
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · simpa [washout, field, G₀] using hasDerivAt_const t (1 : ℝ)
  · simpa [washout, field, G₀, F₀] using hasDerivAt_const t (0 : ℝ)
  · simpa [washout, field, F₀] using hasDerivAt_const t (0 : ℝ)
  · simpa [washout, field] using hasDerivAt_const t (0 : ℝ)
  · have h := ((hasDerivAt_neg t).exp).const_mul (2 : ℝ)
    simp only [washout, field, F₀]
    convert h using 1 <;> simp

private theorem washout_tendsto :
    (∀ t, 0 ≤ t → ∀ i, 0 ≤ washout t i) ∧
      ∀ i, i ≠ 0 → Tendsto (fun t => washout t i) atTop (𝓝 0) :=
  tendsto_zero_of_cheater_pos (Dmin := 1) (Dmax := 1) (Smax := 1) G₀_contDiff F₀_contDiff
    (fun E S hE hS => by unfold G₀; positivity) (fun S _ => by simp [G₀])
    (fun E _ => by simp [G₀]) F₀_nonneg F₀_zero (by norm_num) (by norm_num) one_pos one_pos
    (fun _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ => ⟨zero_le_one, le_rfl⟩) washout_isIntegralCurveOn
    (fun i => by fin_cases i <;> simp [washout]) (by simp [washout])

/-! ### The enzyme–substrate complex -/

-- At `(s, p, e, c, x₁, x₂) = (1, 0, 1, 1, 1, 1)` with unit rate constants:
-- `s' = 0 - 1 + 1 = 0`, `p' = 1 - 0 - 0 = 1`, `e' = 0 - 1 + 1 + 1 - 1 = 0`,
-- `c' = 1 - 1 - 1 - 1 = -2`, `x₁' = -1` and `x₂' = -1`.
example : complexField F₀ (4 / 5) 1 1 1 (fun _ => 1) (fun _ => 1) 0 ![1, 0, 1, 1, 1, 1] =
    ![0, 1, 0, -2, -1, -1] := by
  ext i
  fin_cases i <;> norm_num [complexField, F₀]

/-- The washout state of the complex model with a decaying cheater. -/
private def complexWashout (t : ℝ) : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 3 * exp (-t)]

private theorem complexWashout_isIntegralCurveOn :
    IsIntegralCurveOn complexWashout
      (complexField F₀ (4 / 5) 1 1 1 (fun _ => 1) (fun _ => 1)) (Ici 0) := by
  intro t _
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · simpa [complexWashout, complexField] using hasDerivAt_const t (1 : ℝ)
  · simpa [complexWashout, complexField, F₀] using hasDerivAt_const t (0 : ℝ)
  · simpa [complexWashout, complexField, F₀] using hasDerivAt_const t (0 : ℝ)
  · simpa [complexWashout, complexField] using hasDerivAt_const t (0 : ℝ)
  · simpa [complexWashout, complexField] using hasDerivAt_const t (0 : ℝ)
  · have h := ((hasDerivAt_neg t).exp).const_mul (3 : ℝ)
    simp only [complexWashout, complexField, F₀]
    convert h using 1 <;> simp

private theorem complexWashout_tendsto :
    (∀ t, 0 ≤ t → ∀ i, 0 ≤ complexWashout t i) ∧
      ∀ i, i ≠ 0 → Tendsto (fun t => complexWashout t i) atTop (𝓝 0) :=
  complex_tendsto_zero_of_cheater_pos (Dmin := 1) (Dmax := 1) (Smax := 1) F₀_contDiff F₀_nonneg
    F₀_zero (by norm_num) (by norm_num) zero_le_one zero_le_one zero_le_one one_pos
    (fun _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    complexWashout_isIntegralCurveOn (fun i => by fin_cases i <;> simp [complexWashout])
    (by simp [complexWashout])

end DomainsTest.Biology.Dynamics.PublicGoodChemostat
