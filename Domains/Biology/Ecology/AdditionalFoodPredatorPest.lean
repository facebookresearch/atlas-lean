/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The additional-food predator–pest model: predator blow-up

A pest population `x` with logistic growth (carrying capacity `γ`) is eaten by a predator `y` with
a Holling type II functional response, and the predator also receives additional food of quantity
`ξ` with handling-time ratio `α` (its quality is `1 / α` for `α > 0`). With conversion efficiency
`β` and predator death rate `δ` the nondimensional model is

  `x' = x (1 - x / γ) - x y / (1 + α ξ + x)`,
  `y' = β x y / (1 + α ξ + x) + β ξ y / (1 + α ξ + x) - δ y`

(`Params`, `Params.field`, `Params.IsSolution`). If the additional food is of high quality,
`β - δ α > 0`, abundant, `ξ > δ / (β - δ α)`, and `β > δ`, then every solution with positive
initial densities has a pest density that stays positive and tends to `0` and a predator density
that tends to infinity: the pest dies out only asymptotically, and only through an unbounded
predator population. The hypothesis `β > δ` cannot be dropped: for `β < δ < β ξ / (1 + α ξ)`
the predator nullcline off `y = 0` is a vertical line `x = x* > 0`, and for suitable parameters
satisfying the other two hypotheses it meets the pest nullcline at a positive equilibrium
(`infiniteTime_blowUp`).

## Main definitions

* `Params`: the parameters `γ, β, δ > 0` and `α, ξ ≥ 0`.
* `Params.field`, `Params.IsSolution`: the vector field and its solutions on `[0, ∞)`.

## Main results

* `infiniteTime_blowUp`: **predator blow-up and pest extinction in infinite time**. (1) If
  `β - δ α > 0`, `ξ > δ / (β - δ α)` and `β > δ`, every solution on `[0, ∞)` with `x(0) > 0` and
  `y(0) > 0` has `x(t) > 0` for every `t ≥ 0`, `x(t) → 0` and `y(t) → ∞`. (2) If
  `β < δ < β ξ / (1 + α ξ)`, then `x* = (β ξ - δ (1 + α ξ)) / (δ - β) > 0` and, for `y ≠ 0`, the
  predator's rate of change at `(x, y)` vanishes exactly when `x = x*`. (3) For `γ = 10`,
  `β = 1/2`, `δ = 1`, `α = 1/10` and `ξ = 10`, the first two hypotheses of (1) hold while
  `β < δ`, `(6, 16/5)` is a zero of the field, and some solution with positive initial densities
  has a predator density that does not tend to infinity.
* `infiniteTime_blowUp_of_lt`: **predator blow-up in infinite time under abundant additional
  food**. If `β - δ α > 0`, `ξ > δ / (β - δ α)` and `β > δ`, every solution on `[0, ∞)` with
  `x(0) > 0` and `y(0) > 0` has `(x(t), y(t)) → (0, ∞)`.

## Implementation notes

Write `D = 1 + α ξ`. The predator's per-capita growth rate is
`r(x) = β (x + ξ) / (D + x) - δ = (β - δ) - β (D - ξ) / (D + x)`, which is monotone in `x ≥ 0`
between `r(0) = β ξ / D - δ` and `β - δ`, so `r(x) ≥ η = min (β ξ / D - δ, β - δ)` for every
`x ≥ 0` (`predatorRate_ge`), for all parameters. Along a solution with positive initial densities
both densities stay positive (`IsSolution.fst_pos`, from
`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul`, and
`IsSolution.snd_pos`), so `log y` has derivative `r(x) ≥ η` and `y(t) ≥ y(0) e^{η t}`
(`IsSolution.exp_mul_le_snd`). The hypotheses give `η > 0`, so `y → ∞`. The pest density stays
below `B = max (x(0), γ)` (`IsSolution.fst_le_max`), so once `y ≥ 2 (D + B)` the pest's
per-capita growth rate `1 - x / γ - y / (D + x)` is at most `-1`, and `x → 0` by
`MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le`.

For part (2), off `x = -(1 + α ξ)` the predator's rate of change at `(x, y)` is
`y (β (x + ξ) - δ (1 + α ξ + x)) / (1 + α ξ + x)`, which vanishes for `y ≠ 0` exactly at `x*`; at
`x = -(1 + α ξ)` it is `-δ y` (`predator_nullcline`).

`predatorRate` is an undocumented part of the model. Supporting public lemmas:
`one_le_one_add_mul`, `IsSolution.hasDerivAt_fst`, `IsSolution.hasDerivAt_snd`,
`fst_pos_of_hasDerivAt` and `fst_le_max_of_hasDerivAt` (the positivity and the bound of the pest
density for any curve whose pest density follows the pest equation, also used by
`Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition`),
`IsSolution.fst_pos`, `IsSolution.snd_pos`, `IsSolution.fst_le_max`, `predatorRate_ge`,
`IsSolution.exp_mul_le_snd` (for all parameters and positive initial densities,
`y(0) e^{η t} ≤ y(t)` for `t ≥ 0`), `predatorRate_lower_pos` (under the hypotheses of part (1),
`η > 0`), `blowUp_of_abundant_food` (part (1) for given parameters) and `predator_nullcline`
(part (2) for given parameters).

## References

* R. D. Parshad, S. Wickramasooriya, K. Antwi-Fordjour and A. Banerjee, *Additional food causes
  predators to explode — unless the predators compete*, Internat. J. Bifur. Chaos 33 (2023)
  2350034, <https://doi.org/10.1142/s0218127423500347>; numbering as in arXiv:2208.00153, Section
  2.3, system (2), and Section 2.4, Theorem 2.2.
-/

@[expose] public section

open Filter Topology Set

namespace Domains.Biology.Ecology.AdditionalFoodPredatorPest

/-- **Parameters of the additional-food predator–pest model.** The pest carrying capacity `γ > 0`,
the predator's conversion efficiency `β > 0` and death rate `δ > 0`, the handling-time ratio
`α ≥ 0` of the additional food and its quantity `ξ ≥ 0`.

The source's version: the same parameters with `α > 0`, the additional food having quality
`1 / α`.

Source: R. D. Parshad, S. Wickramasooriya, K. Antwi-Fordjour and A. Banerjee, "Additional food
causes predators to explode — unless the predators compete", Internat. J. Bifur. Chaos 33 (2023)
2350034, arXiv:2208.00153, Sections 2.1 and 2.3. -/
structure Params where
  /-- Pest carrying capacity. -/
  γ : ℝ
  /-- Conversion efficiency of the predator. -/
  β : ℝ
  /-- Predator death rate. -/
  δ : ℝ
  /-- Handling-time ratio of the additional food. -/
  α : ℝ
  /-- Quantity of additional food. -/
  ξ : ℝ
  /-- The carrying capacity is positive. -/
  γ_pos : 0 < γ
  /-- The conversion efficiency is positive. -/
  β_pos : 0 < β
  /-- The death rate is positive. -/
  δ_pos : 0 < δ
  /-- The handling-time ratio is nonnegative. -/
  α_nonneg : 0 ≤ α
  /-- The quantity of additional food is nonnegative. -/
  ξ_nonneg : 0 ≤ ξ

namespace Params

variable (p : Params)

/-- **Vector field of the additional-food predator–pest model.** The vector field
`(x (1 - x/γ) - x y/(1 + α ξ + x), β x y/(1 + α ξ + x) + β ξ y/(1 + α ξ + x) - δ y)` at
`(x, y)`, for all real `x` and `y`, with a quotient by `1 + α ξ + x = 0` read as `0`.

The source's version: the same field at densities `x, y ≥ 0`, where `1 + α ξ + x > 0`.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee (2023), arXiv:2208.00153,
Section 2.3, system (2). -/
noncomputable def field (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1 / p.γ) - z.1 * z.2 / (1 + p.α * p.ξ + z.1),
    p.β * z.1 * z.2 / (1 + p.α * p.ξ + z.1) + p.β * p.ξ * z.2 / (1 + p.α * p.ξ + z.1) -
      p.δ * z.2)

/-- **Solution of the additional-food predator–pest model.** `z` solves the model on `[0, ∞)`:
`z'(t) = field (z t)` for every `t ≥ 0`, the derivative at `t = 0` being two-sided, from any
initial point `z(0)`.

The source's version: the solutions of system (2) for `t ≥ 0` from positive initial densities.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee (2023), arXiv:2208.00153,
Section 2.3, system (2), and Theorem 2.2. -/
def IsSolution (z : ℝ → ℝ × ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field (z t)) t

-- The predator's per-capita growth rate `r(x) = β (x + ξ) / (1 + α ξ + x) - δ` at pest density `x`.
noncomputable def predatorRate (x : ℝ) : ℝ :=
  p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) - p.δ

/-! ### Solutions: derivatives, positivity and bounds -/

section Solution

variable {p} {z : ℝ → ℝ × ℝ}

-- `1 + α ξ ≥ 1`.
theorem one_le_one_add_mul : 1 ≤ 1 + p.α * p.ξ := by
  have := mul_nonneg p.α_nonneg p.ξ_nonneg
  linarith

-- Along a solution, the pest and predator densities have the derivatives given by the two
-- components of the field at every `t ≥ 0`.
theorem IsSolution.hasDerivAt_fst (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (z s).1)
      ((z t).1 * (1 - (z t).1 / p.γ) - (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1)) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t ht)

theorem IsSolution.hasDerivAt_snd (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (z s).2)
      (p.β * (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1) +
        p.β * p.ξ * (z t).2 / (1 + p.α * p.ξ + (z t).1) - p.δ * (z t).2) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t ht)

-- A curve whose pest density has, at every `t ≥ 0`, the derivative given by the pest equation
-- `x' = x (1 - x/γ) - x y/(1 + α ξ + x)`, and whose predator density is continuous at every
-- `t ≥ 0`, keeps a positive pest density on `[0, ∞)` if it starts with one: the pest density solves
-- `x' = g(t) x` with `g(t) = 1 - x/γ - y/(1 + α ξ + x)`, which is continuous at every time with
-- `x ≥ 0`. Only the pest equation is used, so this also applies to models that change the predator
-- equation.
theorem fst_pos_of_hasDerivAt
    (hx : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).1)
      ((z t).1 * (1 - (z t).1 / p.γ) - (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1)) t)
    (hy : ∀ t, 0 ≤ t → ContinuousAt (fun s => (z s).2) t) (h₀ : 0 < (z 0).1) {t : ℝ}
    (ht : 0 ≤ t) : 0 < (z t).1 := by
  refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
    (d := fun s => (z s).1)
    (g := fun s => 1 - (z s).1 / p.γ - (z s).2 / (1 + p.α * p.ξ + (z s).1))
    (fun s hs => ?_) (fun s hs hnn => ?_) h₀ ht
  · convert hx s hs using 1
    ring
  · have h1 := (hx s hs).continuousAt
    have h2 := hy s hs
    have hD : 1 + p.α * p.ξ + (z s).1 ≠ 0 := by
      have := p.one_le_one_add_mul
      have : 0 ≤ (z s).1 := hnn
      linarith
    exact ((continuousAt_const.sub (h1.div_const p.γ)).sub
      (h2.div (continuousAt_const.add h1) hD)).continuousWithinAt

-- A solution that starts with a positive pest density keeps it positive on `[0, ∞)`.
theorem IsSolution.fst_pos (hz : p.IsSolution z) (h₀ : 0 < (z 0).1) {t : ℝ} (ht : 0 ≤ t) :
    0 < (z t).1 :=
  fst_pos_of_hasDerivAt (fun _ hs => hz.hasDerivAt_fst hs)
    (fun _ hs => (hz.hasDerivAt_snd hs).continuousAt) h₀ ht

-- A solution that starts with positive densities keeps a positive predator density on `[0, ∞)`.
theorem IsSolution.snd_pos (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < (z t).2 := by
  refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
    (d := fun s => (z s).2) (g := fun s => p.predatorRate (z s).1) (fun s hs => ?_)
    (fun s hs _ => ?_) h₀₂ ht
  · convert hz.hasDerivAt_snd hs using 1
    simp only [predatorRate]
    ring
  · have h1 := (hz.hasDerivAt_fst hs).continuousAt
    have hD : 1 + p.α * p.ξ + (z s).1 ≠ 0 := by
      have := p.one_le_one_add_mul
      have := hz.fst_pos h₀₁ hs
      linarith
    exact (((continuousAt_const.mul (h1.add continuousAt_const)).div
      (continuousAt_const.add h1) hD).sub continuousAt_const).continuousWithinAt

-- A curve whose pest density has, at every `t ≥ 0`, the derivative given by the pest equation,
-- with a positive pest density and a nonnegative predator density on `[0, ∞)`, keeps its pest
-- density at most the larger of its initial value and the carrying capacity. Only the pest
-- equation is used.
theorem fst_le_max_of_hasDerivAt
    (hx : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).1)
      ((z t).1 * (1 - (z t).1 / p.γ) - (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1)) t)
    (hxpos : ∀ t, 0 ≤ t → 0 < (z t).1) (hynn : ∀ t, 0 ≤ t → 0 ≤ (z t).2) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 ≤ max (z 0).1 p.γ :=
  MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0)
    (fun s hs => hx s hs) (le_max_left _ _) (fun s hs h1 _ => by
      have hx := hxpos s hs
      have hy := hynn s hs
      have hγ : p.γ < (z s).1 := (le_max_right _ _).trans_lt h1
      have hlog : (z s).1 * (1 - (z s).1 / p.γ) ≤ 0 := by
        have : 1 - (z s).1 / p.γ < 0 := by rw [sub_neg, one_lt_div p.γ_pos]; exact hγ
        nlinarith
      have hpred : 0 ≤ (z s).1 * (z s).2 / (1 + p.α * p.ξ + (z s).1) := by
        have := p.one_le_one_add_mul
        have : 0 < 1 + p.α * p.ξ + (z s).1 := by linarith
        positivity
      rw [zero_mul]
      linarith) t ht

-- Along a solution with positive initial densities, the pest density never exceeds the larger
-- of its initial value and the carrying capacity.
theorem IsSolution.fst_le_max (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    {t : ℝ} (ht : 0 ≤ t) : (z t).1 ≤ max (z 0).1 p.γ :=
  fst_le_max_of_hasDerivAt (fun _ hs => hz.hasDerivAt_fst hs) (fun _ hs => hz.fst_pos h₀₁ hs)
    (fun _ hs => (hz.snd_pos h₀₁ h₀₂ hs).le) ht

end Solution

/-! ### The predator's per-capita growth rate -/

-- For every pest density `x ≥ 0`, the predator's per-capita growth rate is at least
-- `min (β ξ / (1 + α ξ) - δ, β - δ)`: it is monotone in `x`, between its value at `x = 0` and its
-- limit `β - δ`.
theorem predatorRate_ge {x : ℝ} (hx : 0 ≤ x) :
    min (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) ≤ p.predatorRate x := by
  have hD := p.one_le_one_add_mul
  have hβ := p.β_pos
  have hξ := p.ξ_nonneg
  have hDx : 0 < 1 + p.α * p.ξ + x := by linarith
  have hD0 : 0 < 1 + p.α * p.ξ := by linarith
  unfold predatorRate
  rcases le_total p.ξ (1 + p.α * p.ξ) with h | h
  · -- `ξ ≤ 1 + α ξ`: the rate is at least its value at `x = 0`
    refine (min_le_left _ _).trans ?_
    have : p.β * p.ξ / (1 + p.α * p.ξ) ≤ p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) := by
      rw [div_le_div_iff₀ hD0 hDx]
      nlinarith [mul_nonneg hβ.le (mul_nonneg hx (sub_nonneg.mpr h))]
    linarith
  · -- `ξ ≥ 1 + α ξ`: the rate is at least `β - δ`
    refine (min_le_right _ _).trans ?_
    have : p.β ≤ p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) := by
      rw [le_div_iff₀ hDx]
      nlinarith
    linarith

-- Under the hypotheses of the theorem, the lower bound `min (β ξ / (1 + α ξ) - δ, β - δ)` on the
-- predator's per-capita growth rate is positive.
theorem predatorRate_lower_pos (h₁ : 0 < p.β - p.δ * p.α) (h₂ : p.δ / (p.β - p.δ * p.α) < p.ξ)
    (h₃ : p.δ < p.β) : 0 < min (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) := by
  have hD := p.one_le_one_add_mul
  refine lt_min ?_ (by linarith)
  rw [sub_pos, lt_div_iff₀ (by linarith)]
  rw [div_lt_iff₀ h₁] at h₂
  nlinarith

variable {p} {z : ℝ → ℝ × ℝ}

-- Along a solution with positive initial densities, the predator density grows at least
-- exponentially: `y(0) e^{η t} ≤ y(t)` for `t ≥ 0`, with `η = min (β ξ / (1 + α ξ) - δ, β - δ)`.
theorem IsSolution.exp_mul_le_snd (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    {t : ℝ} (ht : 0 ≤ t) :
    (z 0).2 * Real.exp (min (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) * t) ≤ (z t).2 := by
  set η := min (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) with hη
  have hy : ∀ s, 0 ≤ s → 0 < (z s).2 := fun s hs => hz.snd_pos h₀₁ h₀₂ hs
  -- `-log y` drops at rate at least `η`
  have hlog : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => -Real.log (z s).2)
      (-p.predatorRate (z s).1) (Ici 0) s := by
    intro s hs
    have := ((hz.hasDerivAt_snd hs).log (hy s hs).ne').neg
    convert this.hasDerivWithinAt using 1
    have hD : 1 + p.α * p.ξ + (z s).1 ≠ 0 := by
      have := p.one_le_one_add_mul
      have := hz.fst_pos h₀₁ hs
      linarith
    have hy0 := (hy s hs).ne'
    simp only [predatorRate]
    field_simp
  have hdrop := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := η) le_rfl ht
    hlog fun τ hτ => neg_le_neg (p.predatorRate_ge (hz.fst_pos h₀₁ hτ.1).le)
  simp only [sub_zero] at hdrop
  have hle : Real.log (z 0).2 + η * t ≤ Real.log (z t).2 := by linarith
  calc (z 0).2 * Real.exp (η * t) = Real.exp (Real.log (z 0).2 + η * t) := by
        rw [Real.exp_add, Real.exp_log h₀₂]
    _ ≤ Real.exp (Real.log (z t).2) := Real.exp_le_exp.mpr hle
    _ = (z t).2 := Real.exp_log (hy t ht)

/-! ### Predator blow-up -/

-- If `β - δ α > 0`, `ξ > δ / (β - δ α)` and `β > δ`, every solution with positive initial densities
-- has a pest density that stays positive and tends to `0` and a predator density that tends to
-- infinity (part 1 of `infiniteTime_blowUp`).
theorem blowUp_of_abundant_food (h₁ : 0 < p.β - p.δ * p.α) (h₂ : p.δ / (p.β - p.δ * p.α) < p.ξ)
    (h₃ : p.δ < p.β) (z : ℝ → ℝ × ℝ) (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1)
    (h₀₂ : 0 < (z 0).2) :
    (∀ t, 0 ≤ t → 0 < (z t).1) ∧ Tendsto (fun t => (z t).1) atTop (𝓝 0) ∧
      Tendsto (fun t => (z t).2) atTop atTop := by
  have hx : ∀ t, 0 ≤ t → 0 < (z t).1 := fun t ht => hz.fst_pos h₀₁ ht
  have hη := p.predatorRate_lower_pos h₁ h₂ h₃
  set η := min (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) with hηdef
  -- the predator density tends to infinity
  have hy : Tendsto (fun t => (z t).2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)).const_mul_atTop h₀₂)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hz.exp_mul_le_snd h₀₁ h₀₂ ht
  refine ⟨hx, ?_, hy⟩
  -- the pest density tends to `0`
  set B := max (z 0).1 p.γ with hB
  have hD := p.one_le_one_add_mul
  have hB0 : 0 < 1 + p.α * p.ξ + B := by
    have : p.γ ≤ B := le_max_right _ _
    linarith [p.γ_pos]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hy.eventually (eventually_ge_atTop (2 * (1 + p.α * p.ξ + B)))).and (eventually_ge_atTop 0))
  have hev : ∀ ε > 0, ∀ᶠ t in atTop, (z t).1 ≤ ε := by
    intro ε hε
    refine MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := T) hε
      (fun t ht => hz.hasDerivAt_fst ((hT T le_rfl).2.trans ht.le)) fun t ht hεx => ?_
    have ht0 : 0 ≤ t := (hT T le_rfl).2.trans ht.le
    have hxt := hx t ht0
    have hxB : (z t).1 ≤ B := hz.fst_le_max h₀₁ h₀₂ ht0
    have hyt : 2 * (1 + p.α * p.ξ + B) ≤ (z t).2 := (hT t ht.le).1
    have hDt : 0 < 1 + p.α * p.ξ + (z t).1 := by linarith
    -- `x y / (1 + α ξ + x) ≥ 2 x`
    have hpred : 2 * (z t).1 ≤ (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1) := by
      rw [le_div_iff₀ hDt]
      have : 2 * (1 + p.α * p.ξ + (z t).1) ≤ (z t).2 := by linarith
      nlinarith
    have hlog : (z t).1 * (1 - (z t).1 / p.γ) ≤ (z t).1 := by
      have : 0 ≤ (z t).1 / p.γ := div_nonneg hxt.le p.γ_pos.le
      nlinarith
    linarith
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact ha.trans (hx t ht)
  · filter_upwards [hev (a / 2) (by linarith)] with t ht
    linarith

/-! ### The hypothesis `β > δ` -/

-- If `β < δ < β ξ / (1 + α ξ)`, then `x* = (β ξ - δ (1 + α ξ)) / (δ - β) > 0`, and for every `x`
-- and every `y ≠ 0` the predator's rate of change at `(x, y)` vanishes exactly when `x = x*`.
theorem predator_nullcline (h₁ : p.β < p.δ) (h₂ : p.δ < p.β * p.ξ / (1 + p.α * p.ξ)) :
    0 < (p.β * p.ξ - p.δ * (1 + p.α * p.ξ)) / (p.δ - p.β) ∧ ∀ x y : ℝ, y ≠ 0 →
      ((p.field (x, y)).2 = 0 ↔ x = (p.β * p.ξ - p.δ * (1 + p.α * p.ξ)) / (p.δ - p.β)) := by
  have hD := p.one_le_one_add_mul
  have hD0 : 0 < 1 + p.α * p.ξ := by linarith
  have hnum : 0 < p.β * p.ξ - p.δ * (1 + p.α * p.ξ) := by
    rw [lt_div_iff₀ hD0] at h₂
    linarith
  have hden : 0 < p.δ - p.β := by linarith
  have hstar : 0 < (p.β * p.ξ - p.δ * (1 + p.α * p.ξ)) / (p.δ - p.β) := div_pos hnum hden
  refine ⟨hstar, fun x y hy => ?_⟩
  simp only [field]
  by_cases hx : 1 + p.α * p.ξ + x = 0
  · -- at `x = -(1 + α ξ)` the rate of change is `-δ y ≠ 0`, and `x ≠ x*`
    rw [hx, div_zero, div_zero, zero_add, zero_sub, neg_eq_zero]
    constructor
    · intro h
      exact absurd ((mul_eq_zero.mp h).resolve_left p.δ_pos.ne') hy
    · intro h
      linarith
  · have heq : p.β * x * y / (1 + p.α * p.ξ + x) + p.β * p.ξ * y / (1 + p.α * p.ξ + x) -
        p.δ * y = y * (p.β * (x + p.ξ) - p.δ * (1 + p.α * p.ξ + x)) / (1 + p.α * p.ξ + x) := by
      field_simp
    rw [heq, div_eq_zero_iff, mul_eq_zero, eq_div_iff hden.ne']
    constructor
    · rintro ((h | h) | h)
      · exact absurd h hy
      · linarith
      · exact absurd h hx
    · intro h
      exact Or.inl (Or.inr (by linarith))

end Params

/-- **Predator blow-up and pest extinction in infinite time, and the role of `β > δ`.** In the
additional-food predator–pest model:

1. if `β - δ α > 0`, `ξ > δ / (β - δ α)` and `β > δ`, every solution `(x, y)` on `[0, ∞)` with
   `x(0) > 0` and `y(0) > 0` has `x(t) > 0` for every `t ≥ 0`, `x(t) → 0` and `y(t) → ∞` as
   `t → ∞`: the pest dies out only asymptotically, never in finite time, while the predator
   density grows without bound;
2. if `β < δ < β ξ / (1 + α ξ)`, then `x* = (β ξ - δ (1 + α ξ)) / (δ - β) > 0`, and for every `x`
   and every `y ≠ 0` the predator's rate of change at `(x, y)` vanishes exactly when `x = x*`: off
   the line `y = 0`, the predator nullcline is the vertical line `x = x*`;
3. for `γ = 10`, `β = 1/2`, `δ = 1`, `α = 1/10` and `ξ = 10`: `β - δ α > 0` and
   `ξ > δ / (β - δ α)`, while `β < δ`; the point `(6, 16/5)` is a zero of the field; and some
   solution on `[0, ∞)` with positive initial densities has a predator density that does not tend
   to infinity, so that part 1 fails without `β > δ`.

The source's version: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee state part 1, as
`(x(t), y(t)) → (0, ∞)` for every solution from a positive initial point, under `β - δ α > 0` and
`ξ > δ / (β - δ α)` alone, for `α > 0`; their proof assumes `β > δ`. Their conclusion, under the
three hypotheses of part 1, is `infiniteTime_blowUp_of_lt`.

Source: R. D. Parshad, S. Wickramasooriya, K. Antwi-Fordjour and A. Banerjee, "Additional food
causes predators to explode — unless the predators compete", Internat. J. Bifur. Chaos 33 (2023)
2350034, arXiv:2208.00153, Section 2.4, Theorem 2.2 (part 1), with Section 2.3 for the positivity
of the pest density; the proof of part 1, through the lower bound
`min (β ξ / (1 + α ξ) - δ, β - δ)` on the predator's per-capita growth rate, and parts 2 and 3 are
derived here. -/
theorem infiniteTime_blowUp :
    (∀ p : Params, 0 < p.β - p.δ * p.α → p.δ / (p.β - p.δ * p.α) < p.ξ → p.δ < p.β →
      ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
        (∀ t, 0 ≤ t → 0 < (z t).1) ∧ Tendsto (fun t => (z t).1) atTop (𝓝 0) ∧
          Tendsto (fun t => (z t).2) atTop atTop) ∧
    (∀ p : Params, p.β < p.δ → p.δ < p.β * p.ξ / (1 + p.α * p.ξ) →
      0 < (p.β * p.ξ - p.δ * (1 + p.α * p.ξ)) / (p.δ - p.β) ∧ ∀ x y : ℝ, y ≠ 0 →
        ((p.field (x, y)).2 = 0 ↔ x = (p.β * p.ξ - p.δ * (1 + p.α * p.ξ)) / (p.δ - p.β))) ∧
    (∀ p : Params, p.γ = 10 → p.β = 1 / 2 → p.δ = 1 → p.α = 1 / 10 → p.ξ = 10 →
      0 < p.β - p.δ * p.α ∧ p.δ / (p.β - p.δ * p.α) < p.ξ ∧ p.β < p.δ ∧
        p.field (6, 16 / 5) = (0, 0) ∧
        ∃ z : ℝ → ℝ × ℝ, p.IsSolution z ∧ 0 < (z 0).1 ∧ 0 < (z 0).2 ∧
          ¬ Tendsto (fun t => (z t).2) atTop atTop) := by
  refine ⟨fun p h₁ h₂ h₃ z hz h₀₁ h₀₂ => p.blowUp_of_abundant_food h₁ h₂ h₃ z hz h₀₁ h₀₂,
    fun p h₁ h₂ => p.predator_nullcline h₁ h₂, fun p hγ hβ hδ hα hξ => ?_⟩
  have hfield : p.field (6, 16 / 5) = (0, 0) := by
    simp only [Params.field, hγ, hβ, hδ, hα, hξ]
    norm_num
  refine ⟨by rw [hβ, hδ, hα]; norm_num, by rw [hβ, hδ, hα, hξ]; norm_num, by rw [hβ, hδ]; norm_num,
    hfield, fun _ => ((6 : ℝ), (16 / 5 : ℝ)), fun t _ => ?_, by norm_num, by norm_num, ?_⟩
  · rw [hfield]
    exact hasDerivAt_const t _
  · intro h
    obtain ⟨t, ht⟩ := (h.eventually (eventually_gt_atTop (4 : ℝ))).exists
    norm_num at ht

/-- **Predator blow-up in infinite time under abundant additional food.** Consider the
additional-food predator–pest model

  `x' = x (1 - x / γ) - x y / (1 + α ξ + x)`,
  `y' = β x y / (1 + α ξ + x) + β ξ y / (1 + α ξ + x) - δ y`

for a pest density `x` and a predator density `y`, with pest carrying capacity `γ > 0`,
conversion efficiency `β > 0`, predator death rate `δ > 0`, handling-time ratio `α ≥ 0` of the
additional food and quantity of additional food `ξ ≥ 0` (`Params`); the field is taken at all
real `(x, y)`, a quotient by `1 + α ξ + x = 0` being read as `0`, which happens only at negative
`x`. If `β - δ α > 0`, `ξ > δ / (β - δ α)` and `β > δ`, then every solution `(x, y)` on `[0, ∞)`,
a curve whose derivative at every `t ≥ 0` is the field, two-sided at `t = 0`
(`Params.IsSolution`), with `x(0) > 0` and `y(0) > 0` has `(x(t), y(t)) → (0, ∞)` as `t → ∞`:
`x(t) → 0` and `y(t) → ∞`.

The source's version: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee state this for
`α > 0` under `β - δ α > 0` and `ξ > δ / (β - δ α)` alone, and their proof begins "WLOG β > δ".
Without `β > δ` the conclusion fails: part 3 of `infiniteTime_blowUp` gives parameters satisfying
the other two hypotheses for which a solution with positive initial densities has a bounded
predator density.

Source: R. D. Parshad, S. Wickramasooriya, K. Antwi-Fordjour and A. Banerjee, "Additional food
causes predators to explode — unless the predators compete", Internat. J. Bifur. Chaos 33 (2023)
2350034, arXiv:2208.00153, Section 2.4, Theorem 2.2, with the hypothesis `β > δ` of its proof. -/
theorem infiniteTime_blowUp_of_lt (p : Params) (h₁ : 0 < p.β - p.δ * p.α)
    (h₂ : p.δ / (p.β - p.δ * p.α) < p.ξ) (h₃ : p.δ < p.β) (z : ℝ → ℝ × ℝ) (hz : p.IsSolution z)
    (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto (fun t => (z t).1) atTop (𝓝 0) ∧ Tendsto (fun t => (z t).2) atTop atTop :=
  (p.blowUp_of_abundant_food h₁ h₂ h₃ z hz h₀₁ h₀₂).2

end Domains.Biology.Ecology.AdditionalFoodPredatorPest
