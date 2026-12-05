/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Biology.Ecology.AdditionalFoodPredatorPest
import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-patch additional-food model: drift prevents predator blow-up

An additional-food patch `Ω₁` (pest `x₁`, predator `y₁`) and a crop field `Ω₂` (pest `x₂`, predator
`y₂`) are coupled by a one-way drift of predators, at rate `q₁` out of `Ω₁` and arriving in `Ω₂` at
rate `q₂`; additional food of quantity `ξ` and quality `1 / α` is supplied only in `Ω₁`:

  `x₁' = x₁ (1 - x₁ / k_p) - x₁ y₁ / (1 + x₁ + α ξ)`,
  `y₁' = ε₁ (x₁ + ξ) / (1 + x₁ + α ξ) · y₁ - δ₁ y₁ - q₁ y₁`,
  `x₂' = x₂ (1 - x₂ / k_c) - x₂ y₂ / (1 + x₂)`,
  `y₂' = ε₂ x₂ / (1 + x₂) · y₂ - δ₂ y₂ + q₂ y₁`

(`Params`, `Params.field`, `Params.IsSolution`).

* Without drift out of `Ω₁` (`q₁ = 0`), the patch `Ω₁` is the single-patch additional-food model
  of `Domains.Biology.Ecology.AdditionalFoodPredatorPest`, so for `ε₁ > δ₁`, `ε₁ > α δ₁` and
  `ξ > δ₁ / (ε₁ - α δ₁)` the predator density `y₁` of every solution with positive initial
  densities in `Ω₁` tends to infinity.
* With drift, if `ε₁ ξ / (1 + α ξ) < δ₁ + q₁`, the predator density `y₁` of every solution with
  positive initial densities `x₁(0), y₁(0)` stays bounded for all time, whatever the arrival rate
  `q₂ ≥ 0`.

Both are `drift_prevents_blowUp`. That both predator densities stay positive, and that `y₂` stays
bounded too, is `drift_keeps_predators_positive_and_bounded`.

## Main definitions

* `Params`: the parameters.
* `Params.field`, `Params.IsSolution`: the vector field and its solutions on `[0, ∞)`.

## Main results

* `drift_prevents_blowUp`: **drift prevents predator blow-up**. (1) If `q₁ = 0`, `ε₁ > δ₁`,
  `ε₁ > α δ₁` and `ξ > δ₁ / (ε₁ - α δ₁)`, then `y₁(t) → ∞` along every solution with
  `x₁(0), y₁(0) > 0`. (2) If `ε₁ ξ / (1 + α ξ) < δ₁ + q₁`, then every solution with
  `x₁(0), y₁(0) > 0` has `y₁` bounded on `[0, ∞)`.
* `drift_keeps_predators_positive_and_bounded`: under the hypothesis of (2), both predator
  densities `y₁` and `y₂` stay positive and bounded on `[0, ∞)`.

## Implementation notes

States are vectors `x : Fin 4 → ℝ` with `x 0 = x₁`, `x 1 = y₁`, `x 2 = x₂` and `x 3 = y₂`.

Part (1): for `q₁ = 0`, the curve `(x₁, y₁)` solves the single-patch model with carrying capacity
`k_p`, conversion efficiency `ε₁`, death rate `δ₁` and the same additional food
(`IsSolution.isSolution_patchOne`), and part 1 of
`Domains.Biology.Ecology.AdditionalFoodPredatorPest.infiniteTime_blowUp` applies.

Part (2): the densities stay positive (`IsSolution.pos_patchOne` for `x₁` and `y₁`, from
`x₁(0), y₁(0) > 0` alone, and `IsSolution.pos` for all four, from
`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul` for `x₁`, `y₁` and `x₂`,
and from `y₂' ≥ -δ₂ y₂` by `MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt` for `y₂`). With
`c = δ₁ + q₁ - ε₁ ξ / (1 + α ξ) > 0`, the total `W₁ = ε₁ x₁ + y₁` has
`W₁' = ε₁ x₁ (1 - x₁ / k_p) + ε₁ ξ y₁ / (1 + x₁ + α ξ) - (δ₁ + q₁) y₁
  ≤ ε₁ k_p (1 + c)² / 4 - c W₁`, so `y₁ ≤ W₁ ≤ max (W₁(0), ε₁ k_p (1 + c)² / (4 c)) = C₁`
(`IsSolution.weightedOne_le`). Then `W₂ = ε₂ x₂ + y₂` has
`W₂' = ε₂ x₂ (1 - x₂ / k_c) - δ₂ y₂ + q₂ y₁ ≤ ε₂ k_c (1 + δ₂)² / 4 + q₂ C₁ - δ₂ W₂`, so `y₂ ≤ W₂` is
bounded too (`IsSolution.weightedTwo_le`); both bounds come from
`MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici`. The hypothesis
`1 < δ₁ + q₁` of the source is not needed.

Supporting public lemmas: `Params.patchOne` (the single-patch model of `Ω₁` without drift),
`IsSolution.hasDerivAt_apply`, `IsSolution.isSolution_patchOne`, `IsSolution.pos_patchOne`,
`IsSolution.pos`, `IsSolution.weightedOne_le` and `IsSolution.weightedTwo_le`.

## References

* U. Verma, A. Banerjee and R. D. Parshad, *T(w)o patch or not T(w)o patch: a novel biocontrol
  model*, Math. Methods Appl. Sci. 49 (2026), no. 13, 14697–14743,
  <https://doi.org/10.1002/mma.70800>: Section 2, model (3), and Section 2.1, Theorem 1 (preprint
  arXiv:2310.17003).
-/

@[expose] public section

open Filter Topology Set

namespace Domains.Biology.Ecology.TwoPatchAdditionalFood

/-- **Parameters of the two-patch additional-food model.** The pest carrying capacities `k_p` of
the additional-food patch `Ω₁` and `k_c` of the crop field `Ω₂`, the handling-time ratio `α ≥ 0`
and the quantity `ξ ≥ 0` of the additional food supplied in `Ω₁`, the conversion efficiencies
`ε₁, ε₂ > 0` and death rates `δ₁, δ₂ > 0` of the predators in the two patches, the rate `q₁ ≥ 0` of
the predators' drift out of `Ω₁` and the rate `q₂ ≥ 0` at which they arrive in `Ω₂`, with
`k_p, k_c > 0`.

The source's version: the same parameters, with food quality `1 / α`, `εᵢ > δᵢ`, and drift rates
with `q₁ > q₂`.

Source: U. Verma, A. Banerjee and R. D. Parshad, "T(w)o patch or not T(w)o patch: a novel
biocontrol model", Math. Methods Appl. Sci. 49 (2026), no. 13, 14697–14743, Section 2, model (3);
numbering of arXiv:2310.17003v2 (the version read): Section 2, pp. 4–5, model (2.1), and
Section 2.1, Theorem 1.
-/
structure Params where
  /-- Pest carrying capacity in the additional-food patch. -/
  kp : ℝ
  /-- Pest carrying capacity in the crop field. -/
  kc : ℝ
  /-- Handling-time ratio of the additional food. -/
  α : ℝ
  /-- Quantity of additional food. -/
  ξ : ℝ
  /-- Conversion efficiency of the predators in the additional-food patch. -/
  ε₁ : ℝ
  /-- Conversion efficiency of the predators in the crop field. -/
  ε₂ : ℝ
  /-- Death rate of the predators in the additional-food patch. -/
  δ₁ : ℝ
  /-- Death rate of the predators in the crop field. -/
  δ₂ : ℝ
  /-- Rate of drift of the predators out of the additional-food patch. -/
  q₁ : ℝ
  /-- Rate at which drifting predators arrive in the crop field. -/
  q₂ : ℝ
  /-- The carrying capacity in the additional-food patch is positive. -/
  kp_pos : 0 < kp
  /-- The carrying capacity in the crop field is positive. -/
  kc_pos : 0 < kc
  /-- The handling-time ratio is nonnegative. -/
  α_nonneg : 0 ≤ α
  /-- The quantity of additional food is nonnegative. -/
  ξ_nonneg : 0 ≤ ξ
  /-- The conversion efficiency in the additional-food patch is positive. -/
  ε₁_pos : 0 < ε₁
  /-- The conversion efficiency in the crop field is positive. -/
  ε₂_pos : 0 < ε₂
  /-- The death rate in the additional-food patch is positive. -/
  δ₁_pos : 0 < δ₁
  /-- The death rate in the crop field is positive. -/
  δ₂_pos : 0 < δ₂
  /-- The drift rate out of the additional-food patch is nonnegative. -/
  q₁_nonneg : 0 ≤ q₁
  /-- The arrival rate in the crop field is nonnegative. -/
  q₂_nonneg : 0 ≤ q₂

namespace Params

variable (p : Params)

/-- **Vector field of the two-patch additional-food model.** At the state `(x₁, y₁, x₂, y₂)`, the
vector with components `x₁ (1 - x₁ / k_p) - x₁ y₁ / (1 + x₁ + α ξ)`,
`ε₁ (x₁ + ξ) / (1 + x₁ + α ξ) · y₁ - δ₁ y₁ - q₁ y₁`, `x₂ (1 - x₂ / k_c) - x₂ y₂ / (1 + x₂)` and
`ε₂ x₂ / (1 + x₂) · y₂ - δ₂ y₂ + q₂ y₁`, for all real `x₁, y₁, x₂, y₂`, with a quotient by `0`
read as `0`.

The source's version: the right-hand side of model (3).

Source: Verma, Banerjee and Parshad, Math. Methods Appl. Sci. 49 (2026), Section 2, model (3);
numbering of arXiv:2310.17003v2 (the version read): Section 2, model (2.1), p. 5. -/
noncomputable def field (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 * (1 - x 0 / p.kp) - x 0 * x 1 / (1 + x 0 + p.α * p.ξ),
    p.ε₁ * (x 0 + p.ξ) / (1 + x 0 + p.α * p.ξ) * x 1 - p.δ₁ * x 1 - p.q₁ * x 1,
    x 2 * (1 - x 2 / p.kc) - x 2 * x 3 / (1 + x 2),
    p.ε₂ * x 2 / (1 + x 2) * x 3 - p.δ₂ * x 3 + p.q₂ * x 1]

/-- **Solution of the two-patch additional-food model.** `z` solves the model on `[0, ∞)`:
`z'(t) = field (z t)` for every `t ≥ 0`, the derivative at `t = 0` being two-sided, from any
initial state `z(0)`.

The source's version: the solutions of model (3) for `t ≥ 0`.

Source: Verma, Banerjee and Parshad, Math. Methods Appl. Sci. 49 (2026), Section 2, model (3),
and Section 2.1, Theorem 1. -/
def IsSolution (z : ℝ → Fin 4 → ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field (z t)) t

-- The single-patch additional-food model of the patch `Ω₁` without drift: carrying capacity
-- `k_p`, conversion efficiency `ε₁`, death rate `δ₁` and the same additional food.
def patchOne : AdditionalFoodPredatorPest.Params where
  γ := p.kp
  β := p.ε₁
  δ := p.δ₁
  α := p.α
  ξ := p.ξ
  γ_pos := p.kp_pos
  β_pos := p.ε₁_pos
  δ_pos := p.δ₁_pos
  α_nonneg := p.α_nonneg
  ξ_nonneg := p.ξ_nonneg

section Solution

variable {p} {z : ℝ → Fin 4 → ℝ}

-- Along a solution, each density has the derivative given by its component of the field at every
-- `t ≥ 0`.
theorem IsSolution.hasDerivAt_apply (hz : p.IsSolution z) (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => z s i) (p.field (z t) i) t :=
  hasDerivAt_pi.1 (hz t ht) i

-- Without drift out of `Ω₁`, the densities `(x₁, y₁)` solve the single-patch additional-food model.
theorem IsSolution.isSolution_patchOne (hz : p.IsSolution z) (hq : p.q₁ = 0) :
    p.patchOne.IsSolution fun t => (z t 0, z t 1) := by
  intro t ht
  convert (hz.hasDerivAt_apply 0 ht).prodMk (hz.hasDerivAt_apply 1 ht) using 1
  simp only [AdditionalFoodPredatorPest.Params.field, patchOne, field, hq, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  constructor <;> ring

-- A solution with positive initial densities `x₁(0), y₁(0)` in `Ω₁` keeps them positive on
-- `[0, ∞)`.
theorem IsSolution.pos_patchOne (hz : p.IsSolution z) (h₀₀ : 0 < z 0 0) (h₀₁ : 0 < z 0 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 < z t 0 ∧ 0 < z t 1 := by
  have hc : ∀ i : Fin 4, ∀ s, 0 ≤ s → ContinuousAt (fun s => z s i) s := fun i s hs =>
    (hz.hasDerivAt_apply i hs).continuousAt
  have hαξ := mul_nonneg p.α_nonneg p.ξ_nonneg
  -- the pest in `Ω₁`
  have hx₁ : ∀ s, 0 ≤ s → 0 < z s 0 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul (d := fun s => z s 0)
      (g := fun s => 1 - z s 0 / p.kp - z s 1 / (1 + z s 0 + p.α * p.ξ))
      (fun s hs => by
        convert hz.hasDerivAt_apply 0 hs using 1
        simp [field]
        ring)
      (fun s hs hnn => ((continuousAt_const.sub ((hc 0 s hs).div_const _)).sub
        ((hc 1 s hs).div ((continuousAt_const.add (hc 0 s hs)).add continuousAt_const)
          (show 0 < 1 + z s 0 + p.α * p.ξ by
            have : (0 : ℝ) ≤ z s 0 := hnn
            linarith).ne')).continuousWithinAt)
      h₀₀ hs
  -- the predator in `Ω₁`
  have hy₁ : ∀ s, 0 ≤ s → 0 < z s 1 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul (d := fun s => z s 1)
      (g := fun s => p.ε₁ * (z s 0 + p.ξ) / (1 + z s 0 + p.α * p.ξ) - p.δ₁ - p.q₁)
      (fun s hs => by
        convert hz.hasDerivAt_apply 1 hs using 1
        simp [field]
        ring)
      (fun s hs _ => ((((continuousAt_const.mul ((hc 0 s hs).add continuousAt_const)).div
        ((continuousAt_const.add (hc 0 s hs)).add continuousAt_const)
          (show 0 < 1 + z s 0 + p.α * p.ξ by linarith [hx₁ s hs]).ne').sub continuousAt_const).sub
            continuousAt_const).continuousWithinAt)
      h₀₁ hs
  exact ⟨hx₁ t ht, hy₁ t ht⟩

-- A solution with positive initial densities keeps them positive on `[0, ∞)`.
theorem IsSolution.pos (hz : p.IsSolution z) (h0 : ∀ i, 0 < z 0 i) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 4) : 0 < z t i := by
  have hc : ∀ i : Fin 4, ∀ s, 0 ≤ s → ContinuousAt (fun s => z s i) s := fun i s hs =>
    (hz.hasDerivAt_apply i hs).continuousAt
  have hx₁ : ∀ s, 0 ≤ s → 0 < z s 0 := fun s hs => (hz.pos_patchOne (h0 0) (h0 1) hs).1
  have hy₁ : ∀ s, 0 ≤ s → 0 < z s 1 := fun s hs => (hz.pos_patchOne (h0 0) (h0 1) hs).2
  -- the pest in `Ω₂`
  have hx₂ : ∀ s, 0 ≤ s → 0 < z s 2 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul (d := fun s => z s 2)
      (g := fun s => 1 - z s 2 / p.kc - z s 3 / (1 + z s 2))
      (fun s hs => by
        convert hz.hasDerivAt_apply 2 hs using 1
        simp [field]
        ring)
      (fun s hs hnn => ((continuousAt_const.sub ((hc 2 s hs).div_const _)).sub
        ((hc 3 s hs).div (continuousAt_const.add (hc 2 s hs))
          (show 0 < 1 + z s 2 by
            have : (0 : ℝ) ≤ z s 2 := hnn
            linarith).ne')).continuousWithinAt)
      (h0 2) hs
  -- the predator in `Ω₂`: `y₂' ≥ -δ₂ y₂`
  have hy₂ : ∀ s, 0 ≤ s → 0 < z s 3 := fun s hs => by
    have h := MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt (u := fun s => z s 3)
      (k := -p.δ₂) (fun s hs => hz.hasDerivAt_apply 3 hs) (h0 3) (fun s hs hpos => by
        have hx := hx₂ s hs
        have hy := hy₁ s hs
        have hq := p.q₂_nonneg
        have h1 : 0 ≤ p.ε₂ * z s 2 / (1 + z s 2) * z s 3 := by have := p.ε₂_pos; positivity
        have h2 : 0 ≤ p.q₂ * z s 1 := mul_nonneg hq hy.le
        simp only [field, Fin.isValue, Matrix.cons_val]
        linarith) hs
    exact lt_of_lt_of_le (mul_pos (h0 3) (Real.exp_pos _)) h
  fin_cases i
  · exact hx₁ t ht
  · exact hy₁ t ht
  · exact hx₂ t ht
  · exact hy₂ t ht

-- If `ε₁ ξ / (1 + α ξ) < δ₁ + q₁`, the total `W₁ = ε₁ x₁ + y₁` of a solution with positive initial
-- densities `x₁(0), y₁(0)` stays below `max (W₁(0), ε₁ k_p (1 + c)² / (4 c))`, where
-- `c = δ₁ + q₁ - ε₁ ξ / (1 + α ξ)`.
theorem IsSolution.weightedOne_le (hd : p.ε₁ * p.ξ / (1 + p.α * p.ξ) < p.δ₁ + p.q₁)
    (hz : p.IsSolution z) (h₀₀ : 0 < z 0 0) (h₀₁ : 0 < z 0 1) {t : ℝ} (ht : 0 ≤ t) :
    p.ε₁ * z t 0 + z t 1 ≤ max (p.ε₁ * z 0 0 + z 0 1)
      (p.ε₁ * p.kp * (1 + (p.δ₁ + p.q₁ - p.ε₁ * p.ξ / (1 + p.α * p.ξ))) ^ 2 /
        (4 * (p.δ₁ + p.q₁ - p.ε₁ * p.ξ / (1 + p.α * p.ξ)))) := by
  set c := p.δ₁ + p.q₁ - p.ε₁ * p.ξ / (1 + p.α * p.ξ) with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set A := p.ε₁ * p.kp * (1 + c) ^ 2 / 4 with hA
  have hAc : p.ε₁ * p.kp * (1 + c) ^ 2 / (4 * c) = A / c := by rw [hA]; field_simp
  rw [hAc]
  have hαξ := mul_nonneg p.α_nonneg p.ξ_nonneg
  have hW : ∀ s, 0 ≤ s → HasDerivAt (fun s => p.ε₁ * z s 0 + z s 1)
      (p.ε₁ * p.field (z s) 0 + p.field (z s) 1) s := fun s hs =>
    ((hz.hasDerivAt_apply 0 hs).const_mul p.ε₁).add (hz.hasDerivAt_apply 1 hs)
  refine MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -c) hW
    (le_max_left _ _) (fun s hs hlt _ => ?_) t ht
  have hx := (hz.pos_patchOne h₀₀ h₀₁ hs).1
  have hy := (hz.pos_patchOne h₀₀ h₀₁ hs).2
  have hε := p.ε₁_pos
  have hkp := p.kp_pos
  have hξ := p.ξ_nonneg
  set x := z s 0
  set y := z s 1
  have hD : 1 ≤ 1 + p.α * p.ξ := by linarith
  have hDx : 0 < 1 + x + p.α * p.ξ := by linarith
  -- `W₁' = ε₁ x₁ (1 - x₁ / k_p) + ε₁ ξ y₁ / (1 + x₁ + α ξ) - (δ₁ + q₁) y₁`
  have hder : p.ε₁ * p.field (z s) 0 + p.field (z s) 1 =
      p.ε₁ * x * (1 - x / p.kp) + p.ε₁ * p.ξ * y / (1 + x + p.α * p.ξ) - (p.δ₁ + p.q₁) * y := by
    simp only [field, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, x, y]
    field_simp
    ring
  -- `ε₁ ξ y₁ / (1 + x₁ + α ξ) ≤ ε₁ ξ y₁ / (1 + α ξ)`
  have hfood : p.ε₁ * p.ξ * y / (1 + x + p.α * p.ξ) ≤ p.ε₁ * p.ξ / (1 + p.α * p.ξ) * y := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  -- `ε₁ x (1 + c - x / k_p) ≤ A`
  have hquad : p.ε₁ * x * (1 + c - x / p.kp) ≤ A := by
    have : A - p.ε₁ * x * (1 + c - x / p.kp) = p.ε₁ * (x - p.kp * (1 + c) / 2) ^ 2 / p.kp := by
      rw [hA]
      field_simp
      ring
    have : 0 ≤ p.ε₁ * (x - p.kp * (1 + c) / 2) ^ 2 / p.kp := by positivity
    linarith
  have hmax : A / c ≤ max (p.ε₁ * z 0 0 + z 0 1) (A / c) := le_max_right _ _
  have hAc' : c * (A / c) = A := by field_simp
  rw [hder]
  have hcy : c * y = (p.δ₁ + p.q₁) * y - p.ε₁ * p.ξ / (1 + p.α * p.ξ) * y := by rw [hc]; ring
  nlinarith [mul_le_mul_of_nonneg_left hmax hcpos.le]

-- If moreover the total `W₁` of patch `Ω₁` stays below `C₁`, the total `W₂ = ε₂ x₂ + y₂` stays
-- below `max (W₂(0), (ε₂ k_c (1 + δ₂)² / 4 + q₂ C₁) / δ₂)`.
theorem IsSolution.weightedTwo_le (hz : p.IsSolution z) (h0 : ∀ i, 0 < z 0 i) {C₁ : ℝ}
    (hC₁ : ∀ t, 0 ≤ t → p.ε₁ * z t 0 + z t 1 ≤ C₁) {t : ℝ} (ht : 0 ≤ t) :
    p.ε₂ * z t 2 + z t 3 ≤ max (p.ε₂ * z 0 2 + z 0 3)
      ((p.ε₂ * p.kc * (1 + p.δ₂) ^ 2 / 4 + p.q₂ * C₁) / p.δ₂) := by
  have hδ := p.δ₂_pos
  set B := p.ε₂ * p.kc * (1 + p.δ₂) ^ 2 / 4 + p.q₂ * C₁ with hB
  have hW : ∀ s, 0 ≤ s → HasDerivAt (fun s => p.ε₂ * z s 2 + z s 3)
      (p.ε₂ * p.field (z s) 2 + p.field (z s) 3) s := fun s hs =>
    ((hz.hasDerivAt_apply 2 hs).const_mul p.ε₂).add (hz.hasDerivAt_apply 3 hs)
  refine MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -p.δ₂) hW
    (le_max_left _ _) (fun s hs hlt _ => ?_) t ht
  have hx₁ := hz.pos h0 hs 0
  have hy₁ : z s 1 ≤ C₁ := by have := hC₁ s hs; nlinarith [p.ε₁_pos]
  have hε := p.ε₂_pos
  have hkc := p.kc_pos
  have hq := p.q₂_nonneg
  set x := z s 2
  set y := z s 3
  -- `W₂' = ε₂ x₂ (1 - x₂ / k_c) - δ₂ y₂ + q₂ y₁`
  have hder : p.ε₂ * p.field (z s) 2 + p.field (z s) 3 =
      p.ε₂ * x * (1 - x / p.kc) - p.δ₂ * y + p.q₂ * z s 1 := by
    simp only [field, Fin.isValue, Matrix.cons_val, x, y]
    ring
  -- `ε₂ x (1 + δ₂ - x / k_c) ≤ ε₂ k_c (1 + δ₂)² / 4`
  have hquad : p.ε₂ * x * (1 + p.δ₂ - x / p.kc) ≤ p.ε₂ * p.kc * (1 + p.δ₂) ^ 2 / 4 := by
    have : p.ε₂ * p.kc * (1 + p.δ₂) ^ 2 / 4 - p.ε₂ * x * (1 + p.δ₂ - x / p.kc) =
        p.ε₂ * (x - p.kc * (1 + p.δ₂) / 2) ^ 2 / p.kc := by
      field_simp
      ring
    have : 0 ≤ p.ε₂ * (x - p.kc * (1 + p.δ₂) / 2) ^ 2 / p.kc := by positivity
    linarith
  have hmax : B / p.δ₂ ≤ max (p.ε₂ * z 0 2 + z 0 3) (B / p.δ₂) := le_max_right _ _
  have hBd : p.δ₂ * (B / p.δ₂) = B := by field_simp
  rw [hder]
  nlinarith [mul_le_mul_of_nonneg_left hmax hδ.le, mul_le_mul_of_nonneg_left hy₁ hq]

end Solution

end Params

/-- **With drift, both predator densities of the two-patch additional-food model stay positive
and bounded.** If `ε₁ ξ / (1 + α ξ) < δ₁ + q₁`, then for every arrival rate `q₂ ≥ 0`, every
solution `(x₁, y₁, x₂, y₂)` on `[0, ∞)` with positive initial densities has predator densities that
stay positive and bounded: there is `M` with `0 < y₁(t) ≤ M` and `0 < y₂(t) ≤ M` for every
`t ≥ 0`.

Derived here, not stated in the source: U. Verma, A. Banerjee and R. D. Parshad, "T(w)o patch or
not T(w)o patch: a novel biocontrol model", Math. Methods Appl. Sci. 49 (2026), no. 13,
14697–14743, Section 2.1, Theorem 1, state that "the predator population remains bounded for all
time" under `q₁, q₂ > 0` and `max (1, ε₁ ξ / (1 + α ξ)) < δ₁ + q₁`, and their proof bounds `y₁`
only; they state no positivity of solutions, which their proofs presuppose. The bounds here come
from the weighted totals `ε₁ x₁ + y₁` and `ε₂ x₂ + y₂`. -/
theorem drift_keeps_predators_positive_and_bounded :
    ∀ p : Params, p.ε₁ * p.ξ / (1 + p.α * p.ξ) < p.δ₁ + p.q₁ →
      ∀ z : ℝ → Fin 4 → ℝ, p.IsSolution z → (∀ i, 0 < z 0 i) →
        ∃ M : ℝ, ∀ t, 0 ≤ t → 0 < z t 1 ∧ z t 1 ≤ M ∧ 0 < z t 3 ∧ z t 3 ≤ M := by
  intro p hd z hz h0
  set C₁ := max (p.ε₁ * z 0 0 + z 0 1)
    (p.ε₁ * p.kp * (1 + (p.δ₁ + p.q₁ - p.ε₁ * p.ξ / (1 + p.α * p.ξ))) ^ 2 /
      (4 * (p.δ₁ + p.q₁ - p.ε₁ * p.ξ / (1 + p.α * p.ξ)))) with hC₁
  have hW₁ : ∀ t, 0 ≤ t → p.ε₁ * z t 0 + z t 1 ≤ C₁ := fun t ht =>
    hz.weightedOne_le hd (h0 0) (h0 1) ht
  refine ⟨max C₁ (max (p.ε₂ * z 0 2 + z 0 3)
    ((p.ε₂ * p.kc * (1 + p.δ₂) ^ 2 / 4 + p.q₂ * C₁) / p.δ₂)), fun t ht => ?_⟩
  have hx₁ := hz.pos h0 ht 0
  have hx₂ := hz.pos h0 ht 2
  have h1 := hW₁ t ht
  have h2 := hz.weightedTwo_le h0 hW₁ ht
  have hε₁ := p.ε₁_pos
  have hε₂ := p.ε₂_pos
  refine ⟨hz.pos h0 ht 1, ?_, hz.pos h0 ht 3, ?_⟩
  · have : z t 1 ≤ C₁ := by nlinarith
    exact this.trans (le_max_left _ _)
  · have : z t 3 ≤ max (p.ε₂ * z 0 2 + z 0 3)
        ((p.ε₂ * p.kc * (1 + p.δ₂) ^ 2 / 4 + p.q₂ * C₁) / p.δ₂) := by nlinarith
    exact this.trans (le_max_right _ _)

/-- **Drift prevents predator blow-up in the two-patch additional-food model.** An additional-food
patch `Ω₁` (pest `x₁`, predator `y₁`) and a crop field `Ω₂` (pest `x₂`, predator `y₂`) are coupled
by a one-way drift of predators at rate `q₁` out of `Ω₁`, arriving in `Ω₂` at rate `q₂`:
`x₁' = x₁ (1 - x₁ / k_p) - x₁ y₁ / (1 + x₁ + α ξ)`,
`y₁' = ε₁ (x₁ + ξ) / (1 + x₁ + α ξ) · y₁ - δ₁ y₁ - q₁ y₁`,
`x₂' = x₂ (1 - x₂ / k_c) - x₂ y₂ / (1 + x₂)` and `y₂' = ε₂ x₂ / (1 + x₂) · y₂ - δ₂ y₂ + q₂ y₁`,
with `k_p, k_c > 0`, `δ₁, δ₂ > 0`, `ε₁, ε₂ > 0` and `α, ξ, q₁, q₂ ≥ 0` (positive carrying
capacities, death rates and conversion efficiencies, nonnegative food parameters and drift rates),
where additional food of quantity `ξ` and, for `α > 0`, quality `1 / α` is supplied only in `Ω₁`.
The solutions are taken on `[0, ∞)`. Let `ξ_critical = δ₁ / (ε₁ - α δ₁)`.

1. Without drift out of `Ω₁` (`q₁ = 0`, any `q₂ ≥ 0`), if `ε₁ > δ₁`, `ε₁ > α δ₁` and
   `ξ > ξ_critical`, then every solution with `x₁(0), y₁(0) > 0` has `y₁(t) → ∞` as `t → ∞`: the
   predator population `y₁` blows up in infinite time.
2. With drift, if `ε₁ ξ / (1 + α ξ) < δ₁ + q₁` (in particular if
   `max (1, ε₁ ξ / (1 + α ξ)) < δ₁ + q₁`), then for every arrival rate `q₂ ≥ 0`, the predator
   population `y₁` of every solution with `x₁(0), y₁(0) > 0` remains bounded for all time: there
   is `M` with `|y₁(t)| ≤ M` for every `t ≥ 0`.

Neither part assumes `ε₂ > δ₂`; part 2 needs neither the `1` in the maximum, nor `q₁, q₂ > 0`, nor
any condition on the initial densities `x₂(0), y₂(0)` of the crop field.

Source: U. Verma, A. Banerjee and R. D. Parshad, "T(w)o patch or not T(w)o patch: a novel
biocontrol model", Math. Methods Appl. Sci. 49 (2026), no. 13, 14697–14743, Section 2.1,
Theorem 1, for model (3) with `ε₁ > δ₁` and `ε₂ > δ₂`: part 1 with `q₁ = q₂ = 0`, its threshold
`ξ_critical` presupposing `ε₁ > α δ₁`, and part 2 for `q₁, q₂ > 0` with
`max (1, ε₁ ξ / (1 + α ξ)) < δ₁ + q₁`, where "the predator population remains bounded for all
time"; its proof of part 2 bounds `y₁`. Part 1 is obtained here from part 1 of
`Domains.Biology.Ecology.AdditionalFoodPredatorPest.infiniteTime_blowUp`, and the proof of part 2,
through the weighted total `ε₁ x₁ + y₁`, is derived here. -/
theorem drift_prevents_blowUp :
    (∀ p : Params, p.q₁ = 0 → p.δ₁ < p.ε₁ → p.α * p.δ₁ < p.ε₁ →
      p.δ₁ / (p.ε₁ - p.α * p.δ₁) < p.ξ → ∀ z : ℝ → Fin 4 → ℝ, p.IsSolution z →
        0 < z 0 0 → 0 < z 0 1 → Tendsto (fun t => z t 1) atTop atTop) ∧
    (∀ p : Params, p.ε₁ * p.ξ / (1 + p.α * p.ξ) < p.δ₁ + p.q₁ →
      ∀ z : ℝ → Fin 4 → ℝ, p.IsSolution z → 0 < z 0 0 → 0 < z 0 1 →
        ∃ M : ℝ, ∀ t, 0 ≤ t → |z t 1| ≤ M) := by
  refine ⟨fun p hq hδ hα hξ z hz h₀₁ h₀₂ => ?_, fun p hd z hz h₀₀ h₀₁ => ?_⟩
  · have h₁ : 0 < p.patchOne.β - p.patchOne.δ * p.patchOne.α := by
      simp only [Params.patchOne]
      linarith
    have h₂ : p.patchOne.δ / (p.patchOne.β - p.patchOne.δ * p.patchOne.α) < p.patchOne.ξ := by
      simp only [Params.patchOne]
      rwa [mul_comm p.δ₁ p.α]
    exact (AdditionalFoodPredatorPest.infiniteTime_blowUp.1 p.patchOne h₁ h₂ hδ _
      (hz.isSolution_patchOne hq) h₀₁ h₀₂).2.2
  · refine ⟨max (p.ε₁ * z 0 0 + z 0 1)
      (p.ε₁ * p.kp * (1 + (p.δ₁ + p.q₁ - p.ε₁ * p.ξ / (1 + p.α * p.ξ))) ^ 2 /
        (4 * (p.δ₁ + p.q₁ - p.ε₁ * p.ξ / (1 + p.α * p.ξ)))), fun t ht => ?_⟩
    have hW := hz.weightedOne_le hd h₀₀ h₀₁ ht
    obtain ⟨hx, hy⟩ := hz.pos_patchOne h₀₀ h₀₁ ht
    have hε := p.ε₁_pos
    rw [abs_of_pos hy]
    nlinarith

end Domains.Biology.Ecology.TwoPatchAdditionalFood
