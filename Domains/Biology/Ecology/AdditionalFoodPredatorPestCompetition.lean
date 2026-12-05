/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AdditionalFoodPredatorPest
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The additional-food predator–pest model with predator competition

The additional-food model of `Domains.Biology.Ecology.AdditionalFoodPredatorPest` (a logistic pest
`x` with carrying capacity `γ`, a Holling type II predator `y` with conversion efficiency `β` and
death rate `δ`, additional food of quantity `ξ` and handling-time ratio `α`) with intraspecific
competition among the predators at rate `c ξ`:

  `x' = x (1 - x / γ) - x y / (1 + α ξ + x)`,
  `y' = β x y / (1 + α ξ + x) + β ξ y / (1 + α ξ + x) - δ y - c ξ y²`

(`Params`, `Params.field`). Write `D = 1 + α ξ`. For `ξ > 0`, solutions from positive initial
densities stay positive and bounded, and for `ξ ≤ D` and `δ < β`, `limsup y ≤ (β - δ) / (c ξ)`
(`solution_bounds`). Under the standing
hypotheses `α < 1`, `β > δ α` and `δ / (β - δ α) < ξ < 1 / (1 - α)`, the pest-free state `(0, y*)`
with `y* = ((β - δ α) ξ - δ) / (c ξ D)` is locally exponentially stable below the threshold
`c₃* = ((β - δ α) ξ - δ) / (ξ D²)` and a saddle above it; the interior equilibria are the points
`(x, f(x))`, `f(x) = (1 - x/γ) (D + x)`, with `x` a root in `(0, γ)` of the cubic
`P(x) = c ξ (γ - x) (D + x)² - γ (β (x + ξ) - δ (D + x))`; above `c₃*` these roots number one or
three counted with multiplicity, for `γ > D` and `c₂* < c < c₃*` there are exactly two interior
equilibria, and for `γ > D` and `c < c₁*` none (`competition_thresholds`).

## Main definitions

* `Params`: the parameters of the model without competition and a competition coefficient
  `c > 0`.
* `Params.field`: the vector field. Solutions are `MathlibExt.Analysis.ODE.IsForwardSolution
  p.field`: derivatives `z'(t) = field (z t)` at every `t ≥ 0`, the notion that
  `AdditionalFoodPredatorPest.Params.IsSolution` spells out for the model without competition.

## Main results

* `solution_bounds`: positivity, explicit bounds, and the eventual bound
  `y ≤ (β - δ) / (c ξ) + ε`.
* `competition_thresholds`: **competition thresholds**. The pest-free state and its
  linearization; item 1 (`c > c₃*`): a saddle, and one or three roots in `(0, γ)` counted with
  multiplicity; item 2 (`c < c₃*`): local
  exponential stability, and exactly two interior equilibria for `γ > D` and `c₂* < c < c₃*`;
  item 3 (`γ > D`, `c < c₁*`): no interior equilibrium; and the three parameter sets of the page.

The global statements of the source are stated in
`WantedExt.Biology.Ecology.AdditionalFoodPredatorPestCompetitionWanted`: Dulac's exclusion of
periodic orbits, global attraction of a unique interior equilibrium (item 1), and global
attraction of the pest-free state (item 3).

## Implementation notes

The model reuses `AdditionalFoodPredatorPest.Params`, its field and its per-capita predator growth
rate `predatorRate`, so that `y' = y (r(x) - c ξ y)` with `r(x) = β (x + ξ) / (D + x) - δ`; the
pest equation is unchanged, and positivity and the bound `x ≤ max (x(0), γ)` come from
`AdditionalFoodPredatorPest.Params.fst_pos_of_hasDerivAt` and `fst_le_max_of_hasDerivAt`.

At `(0, y*)` the derivative of the field is lower triangular (`hasFDerivAt_field_pestFree`), so
its eigenvalues are its diagonal entries; local exponential stability follows from
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt` and
`Matrix.IsLowerTriangular.isHurwitz_iff`, carried from `Fin 2 → ℝ` to `ℝ × ℝ` along
`ContinuousLinearEquiv.finTwoArrow`, which preserves the sup norms.

For `x, y > 0`, `(x, y)` is a zero of the field exactly when `x < γ`, `y = f(x)` and `P(x) = 0`
(`field_eq_zero_iff`). `P` has leading coefficient `-c ξ`, `P(0) = γ ξ D² (c - c₃*)` and
`P(γ) < 0`. Two distinct positive roots of a cubic with `P(0) < 0` force the third root to be
negative, which gives item 2 and the first parameter set, after the intermediate value theorem
on each side of a point where `P > 0` (`x = (γ - D) / 2` in item 2, `x = 1/40` in the first
parameter set). Item 1 factors `P` over a root in `(0, γ)` and reads the signs of the remaining
roots off `P(0) > 0` and `P(γ) < 0`. Item 3 compares the nullclines: the predator nullcline
`g(x) = r(x) / (c ξ)` increases from `g(0) = y* > D`, and on `[0, (γ - D) / 2]` it lies above the
line `D + x (γ - D) / γ`, which lies above `f`; beyond `(γ - D) / 2`, `f` decreases while `g`
increases (`eval_cubic_neg`). The same comparison with `γ ≤ D` gives the third parameter set.

The pest-free density `pestFreeDensity`, the pest nullcline `pestNullcline`, the thresholds `c₂`,
`c₃` and `slopeBound` (the third bound of `c₁*`) and the cubic `cubic` are undocumented parts of
the model. Supporting public lemmas: `field_fst`, `field_snd`, `eval_cubic`, `cubic_eq`,
`standing_consequences`, `hasDerivAt_fst`, `hasDerivAt_snd`, `fst_pos`, `snd_pos`, `fst_le_max`,
`predatorRate_le`, `snd_le_max`, `eventually_snd_le`, `pestFreeDensity_pos`, `pestFreeDensity_div`,
`one_sub_pestFreeDensity_div_neg_iff`, `one_sub_pestFreeDensity_div_pos_iff`, `field_pestFree`,
`hasFDerivAt_field_pestFree`, `pestFree_linearization`, `isLocallyExponentiallyStable_pestFree`,
`pestNullcline_pos`, `field_eq_zero_iff`, `interiorEquilibria_eq`, `eval_cubic_zero`,
`eval_cubic_γ`, `eval_cubic'`, `ncard_interiorEquilibria_eq_two`, `card_roots_cubic`,
`eval_cubic_neg`, `interiorEquilibria_eq_empty`, `example_unsquared_bound`,
`example_stable_node` and `example_no_interior`.

## References

* R. D. Parshad, S. Wickramasooriya, K. Antwi-Fordjour and A. Banerjee, *Additional food causes
  predators to explode — unless the predators compete*, Internat. J. Bifur. Chaos 33 (2023)
  2350034, <https://doi.org/10.1142/s0218127423500347>; numbering as in arXiv:2208.00153,
  Sections 3.1, 4.1 and 5.1.
-/

@[expose] public section

open Filter Topology Set Polynomial
open MathlibExt.Analysis.ODE (IsForwardSolution IsLocallyExponentiallyStable)

namespace Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition

/-- **Parameters of the additional-food predator–pest model with predator competition.** The
parameters of the additional-food predator–pest model (pest carrying capacity `γ > 0`, conversion
efficiency `β > 0` and death rate `δ > 0` of the predator, handling-time ratio `α ≥ 0` and quantity
`ξ ≥ 0` of the additional food) together with a competition coefficient `c > 0`.

The source's version: the same parameters with `α > 0`.

Source: R. D. Parshad, S. Wickramasooriya, K. Antwi-Fordjour and A. Banerjee, "Additional food
causes predators to explode — unless the predators compete", Internat. J. Bifur. Chaos 33 (2023)
2350034, arXiv:2208.00153, Section 3.1, system (4). -/
structure Params extends AdditionalFoodPredatorPest.Params where
  /-- Competition coefficient of the predators. -/
  c : ℝ
  /-- The competition coefficient is positive. -/
  c_pos : 0 < c

namespace Params

variable (p : Params)

/-- **Vector field of the additional-food predator–pest model with competition.** The vector field
`(x (1 - x/γ) - x y/(1 + α ξ + x), β x y/(1 + α ξ + x) + β ξ y/(1 + α ξ + x) - δ y - c ξ y²)` at
`(x, y)`, for all real `x` and `y`, with a quotient by `1 + α ξ + x = 0` read as `0`: the field of
the model without competition minus `(0, c ξ y²)`.

The source's version: the same field at densities `x, y ≥ 0`, where `1 + α ξ + x > 0`.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee (2023), arXiv:2208.00153,
Section 3.1, system (4). -/
noncomputable def field (z : ℝ × ℝ) : ℝ × ℝ :=
  p.toParams.field z - (0, p.c * p.ξ * z.2 ^ 2)

-- The predator density `y* = ((β - δ α) ξ - δ) / (c ξ (1 + α ξ))` of the pest-free state `(0, y*)`.
noncomputable def pestFreeDensity : ℝ :=
  ((p.β - p.δ * p.α) * p.ξ - p.δ) / (p.c * p.ξ * (1 + p.α * p.ξ))

-- The pest nullcline `f(x) = (1 - x/γ) (1 + α ξ + x)`.
noncomputable def pestNullcline (x : ℝ) : ℝ := (1 - x / p.γ) * (1 + p.α * p.ξ + x)

-- The threshold `c₂* = 4 γ (β - δ) / (ξ (1 + α ξ + γ)²)`.
noncomputable def c₂ : ℝ := 4 * p.γ * (p.β - p.δ) / (p.ξ * (1 + p.α * p.ξ + p.γ) ^ 2)

-- The threshold `c₃* = ((β - δ α) ξ - δ) / (ξ (1 + α ξ)²)`.
noncomputable def c₃ : ℝ := ((p.β - p.δ * p.α) * p.ξ - p.δ) / (p.ξ * (1 + p.α * p.ξ) ^ 2)

-- The third bound `(4 β / ξ) ((1 + α ξ - ξ) / (1 + α ξ + γ)²) (γ / (γ - (1 + α ξ)))` in `c₁*`.
noncomputable def slopeBound : ℝ :=
  4 * p.β / p.ξ * ((1 + p.α * p.ξ - p.ξ) / (1 + p.α * p.ξ + p.γ) ^ 2) *
    (p.γ / (p.γ - (1 + p.α * p.ξ)))

-- The cubic `P(x) = c ξ (γ - x) (1 + α ξ + x)² - γ (β (x + ξ) - δ (1 + α ξ + x))`, whose roots
-- in `(0, γ)` are the pest densities of the interior equilibria.
noncomputable def cubic : ℝ[X] :=
  C (p.c * p.ξ) * (C p.γ - X) * (C (1 + p.α * p.ξ) + X) ^ 2 -
    C p.γ * (C p.β * (X + C p.ξ) - C p.δ * (C (1 + p.α * p.ξ) + X))

/-! ### The field, the cubic and the standing hypotheses -/

theorem field_fst (z : ℝ × ℝ) :
    (p.field z).1 = z.1 * (1 - z.1 / p.γ) - z.1 * z.2 / (1 + p.α * p.ξ + z.1) := by
  simp [field, AdditionalFoodPredatorPest.Params.field]

theorem field_snd (z : ℝ × ℝ) :
    (p.field z).2 = z.2 * (p.toParams.predatorRate z.1 - p.c * p.ξ * z.2) := by
  simp only [field, AdditionalFoodPredatorPest.Params.field,
    AdditionalFoodPredatorPest.Params.predatorRate, Prod.snd_sub]
  ring

theorem eval_cubic (x : ℝ) : p.cubic.eval x =
    p.c * p.ξ * (p.γ - x) * (1 + p.α * p.ξ + x) ^ 2 -
      p.γ * (p.β * (x + p.ξ) - p.δ * (1 + p.α * p.ξ + x)) := by
  simp [cubic]

-- The cubic in coefficient form, with leading coefficient `-c ξ`.
theorem cubic_eq : p.cubic =
    C (-(p.c * p.ξ)) * X ^ 3 + C (p.c * p.ξ * (p.γ - 2 * (1 + p.α * p.ξ))) * X ^ 2 +
      C (p.c * p.ξ * (2 * p.γ * (1 + p.α * p.ξ) - (1 + p.α * p.ξ) ^ 2) - p.γ * (p.β - p.δ)) * X +
      C (p.c * p.ξ * p.γ * (1 + p.α * p.ξ) ^ 2 -
        p.γ * (p.β * p.ξ - p.δ * (1 + p.α * p.ξ))) :=
  Polynomial.funext fun x => by
    rw [eval_cubic]
    simp
    ring

-- The standing hypotheses `α < 1`, `β > δ α` and `δ / (β - δ α) < ξ < 1 / (1 - α)` give `ξ > 0`,
-- `(β - δ α) ξ - δ > 0`, `ξ < 1 + α ξ` and `δ < β`.
theorem standing_consequences (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α)) :
    0 < p.ξ ∧ 0 < (p.β - p.δ * p.α) * p.ξ - p.δ ∧ p.ξ < 1 + p.α * p.ξ ∧ p.δ < p.β := by
  have hb : 0 < p.β - p.δ * p.α := by linarith
  have ha : 0 < 1 - p.α := by linarith
  have hδ := p.δ_pos
  have h1 : p.δ < p.ξ * (p.β - p.δ * p.α) := by rwa [div_lt_iff₀ hb] at hξ₁
  have h2 : p.ξ * (1 - p.α) < 1 := by rwa [lt_div_iff₀ ha] at hξ₂
  have hξ : 0 < p.ξ := (div_pos hδ hb).trans hξ₁
  refine ⟨hξ, by linarith, by linarith, ?_⟩
  nlinarith [mul_lt_mul_of_pos_right h1 ha, mul_lt_mul_of_pos_left h2 hb]

/-! ### Solutions: positivity and bounds -/

section Solution

variable {p} {z : ℝ → ℝ × ℝ}

theorem hasDerivAt_fst (hz : IsForwardSolution p.field z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (z s).1)
      ((z t).1 * (1 - (z t).1 / p.γ) - (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1)) t := by
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t ht)).congr_deriv
    (p.field_fst (z t))

theorem hasDerivAt_snd (hz : IsForwardSolution p.field z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (z s).2)
      ((z t).2 * (p.toParams.predatorRate (z t).1 - p.c * p.ξ * (z t).2)) t := by
  exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t ht)).congr_deriv
    (p.field_snd (z t))

theorem fst_pos (hz : IsForwardSolution p.field z) (h₀ : 0 < (z 0).1) {t : ℝ} (ht : 0 ≤ t) :
    0 < (z t).1 :=
  AdditionalFoodPredatorPest.Params.fst_pos_of_hasDerivAt (fun _ hs => hasDerivAt_fst hz hs)
    (fun _ hs => (hasDerivAt_snd hz hs).continuousAt) h₀ ht

theorem snd_pos (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < (z t).2 := by
  refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
    (d := fun s => (z s).2)
    (g := fun s => p.toParams.predatorRate (z s).1 - p.c * p.ξ * (z s).2)
    (fun s hs => ?_) (fun s hs _ => ?_) h₀₂ ht
  · convert hasDerivAt_snd hz hs using 1
    ring
  · have h1 := (hasDerivAt_fst hz hs).continuousAt
    have h2 := (hasDerivAt_snd hz hs).continuousAt
    have hD : 1 + p.α * p.ξ + (z s).1 ≠ 0 := by
      have := p.toParams.one_le_one_add_mul
      have := fst_pos hz h₀₁ hs
      linarith
    exact ((((continuousAt_const.mul (h1.add continuousAt_const)).div
      (continuousAt_const.add h1) hD).sub continuousAt_const).sub
      (continuousAt_const.mul h2)).continuousWithinAt

theorem fst_le_max (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    {t : ℝ} (ht : 0 ≤ t) : (z t).1 ≤ max (z 0).1 p.γ :=
  AdditionalFoodPredatorPest.Params.fst_le_max_of_hasDerivAt (fun _ hs => hasDerivAt_fst hz hs)
    (fun _ hs => fst_pos hz h₀₁ hs) (fun _ hs => (snd_pos hz h₀₁ h₀₂ hs).le) ht

end Solution

-- For every `x ≥ 0`, the predator's per-capita growth rate `β (x + ξ) / (1 + α ξ + x) - δ` is at
-- most `max (β ξ / (1 + α ξ) - δ, β - δ)`: it is monotone in `x`, between its value at `x = 0`
-- and its limit `β - δ`.
theorem predatorRate_le {x : ℝ} (hx : 0 ≤ x) :
    p.toParams.predatorRate x ≤ max (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) := by
  have hD := p.toParams.one_le_one_add_mul
  have hβ := p.β_pos
  have hDx : 0 < 1 + p.α * p.ξ + x := by linarith
  have hD0 : 0 < 1 + p.α * p.ξ := by linarith
  unfold AdditionalFoodPredatorPest.Params.predatorRate
  rcases le_total p.ξ (1 + p.α * p.ξ) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) ≤ p.β := by
      rw [div_le_iff₀ hDx]
      nlinarith [mul_le_mul_of_nonneg_left h hβ.le]
    linarith
  · refine le_trans ?_ (le_max_left _ _)
    have : p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) ≤ p.β * p.ξ / (1 + p.α * p.ξ) := by
      rw [div_le_div_iff₀ hDx hD0]
      nlinarith [mul_nonneg hβ.le (mul_nonneg hx (sub_nonneg.mpr h))]
    linarith

section Solution

variable {p} {z : ℝ → ℝ × ℝ}

theorem snd_le_max (hξ : 0 < p.ξ) (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1)
    (h₀₂ : 0 < (z 0).2) {t : ℝ} (ht : 0 ≤ t) :
    (z t).2 ≤ max (z 0).2
      (max (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) / (p.c * p.ξ)) :=
  MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0)
    (fun _ hs => hasDerivAt_snd hz hs) (le_max_left _ _) (fun s hs h1 _ => by
      have hy := snd_pos hz h₀₁ h₀₂ hs
      have hcξ : 0 < p.c * p.ξ := mul_pos p.c_pos hξ
      have hr := p.predatorRate_le (fst_pos hz h₀₁ hs).le
      have hM := (le_max_right _ _).trans_lt h1
      rw [div_lt_iff₀ hcξ] at hM
      rw [zero_mul]
      exact (mul_neg_of_pos_of_neg hy (by linarith)).le) t ht

theorem eventually_snd_le (hξ : 0 < p.ξ) (hξD : p.ξ ≤ 1 + p.α * p.ξ) (hβδ : p.δ < p.β)
    (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, (z t).2 ≤ (p.β - p.δ) / (p.c * p.ξ) + ε := by
  have hcξ : 0 < p.c * p.ξ := mul_pos p.c_pos hξ
  set K := (p.β - p.δ) / (p.c * p.ξ) with hKdef
  have hK : 0 < K := div_pos (by linarith) hcξ
  have hKc : p.c * p.ξ * K = p.β - p.δ := by
    rw [hKdef]; field_simp [p.c_pos.ne', hξ.ne']
  refine MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0)
    (c := p.c * p.ξ * ε * (K + ε)) (by positivity) (fun t ht => hasDerivAt_snd hz ht.le)
    fun t ht hle => ?_
  have hy := snd_pos hz h₀₁ h₀₂ ht.le
  have hx := fst_pos hz h₀₁ ht.le
  have hD := p.toParams.one_le_one_add_mul
  have hDx : 0 < 1 + p.α * p.ξ + (z t).1 := by linarith
  have hr : p.toParams.predatorRate (z t).1 ≤ p.β - p.δ := by
    have : p.β * ((z t).1 + p.ξ) / (1 + p.α * p.ξ + (z t).1) ≤ p.β := by
      rw [div_le_iff₀ hDx]
      nlinarith [mul_le_mul_of_nonneg_left hξD p.β_pos.le]
    unfold AdditionalFoodPredatorPest.Params.predatorRate
    linarith
  have h1 : p.toParams.predatorRate (z t).1 - p.c * p.ξ * (z t).2 ≤ -(p.c * p.ξ * ε) := by
    nlinarith [mul_le_mul_of_nonneg_left hle hcξ.le]
  have h2 := mul_le_mul_of_nonneg_left h1 hy.le
  have h3 : (z t).2 * -(p.c * p.ξ * ε) ≤ (K + ε) * -(p.c * p.ξ * ε) :=
    mul_le_mul_of_nonpos_right hle (by nlinarith)
  linarith

end Solution

/-! ### The pest-free state -/

theorem pestFreeDensity_pos (hξ : 0 < p.ξ) (hv : 0 < (p.β - p.δ * p.α) * p.ξ - p.δ) :
    0 < p.pestFreeDensity := by
  have hD := p.toParams.one_le_one_add_mul
  exact div_pos hv (mul_pos (mul_pos p.c_pos hξ) (by linarith))

-- `y* / (1 + α ξ) = c₃* / c`.
theorem pestFreeDensity_div (hξ : 0 < p.ξ) :
    p.pestFreeDensity / (1 + p.α * p.ξ) = p.c₃ / p.c := by
  have hD := p.toParams.one_le_one_add_mul
  have hc := p.c_pos
  have hD0 : 1 + p.α * p.ξ ≠ 0 := by linarith
  unfold pestFreeDensity c₃
  field_simp

theorem one_sub_pestFreeDensity_div_neg_iff (hξ : 0 < p.ξ) :
    1 - p.pestFreeDensity / (1 + p.α * p.ξ) < 0 ↔ p.c < p.c₃ := by
  rw [p.pestFreeDensity_div hξ, sub_neg, one_lt_div p.c_pos]

theorem one_sub_pestFreeDensity_div_pos_iff (hξ : 0 < p.ξ) :
    0 < 1 - p.pestFreeDensity / (1 + p.α * p.ξ) ↔ p.c₃ < p.c := by
  rw [p.pestFreeDensity_div hξ, sub_pos, div_lt_one p.c_pos]

theorem field_pestFree (hξ : 0 < p.ξ) : p.field (0, p.pestFreeDensity) = 0 := by
  have hD := p.toParams.one_le_one_add_mul
  have hc := p.c_pos
  have hD0 : 1 + p.α * p.ξ ≠ 0 := by linarith
  ext
  · simp [field_fst]
  · rw [field_snd]
    simp only [AdditionalFoodPredatorPest.Params.predatorRate, pestFreeDensity, Prod.snd_zero,
      add_zero, zero_add]
    field_simp
    ring

-- The derivative of the field at the pest-free state `(0, y*)` is the lower-triangular map
-- `(u, v) ↦ ((1 - y*/(1 + α ξ)) u, β (1 + α ξ - ξ) y*/(1 + α ξ)² u - c ξ y* v)`.
theorem hasFDerivAt_field_pestFree (hξ : 0 < p.ξ) :
    HasFDerivAt p.field
      (((1 - p.pestFreeDensity / (1 + p.α * p.ξ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((p.β * (1 + p.α * p.ξ - p.ξ) * p.pestFreeDensity / (1 + p.α * p.ξ) ^ 2) •
            ContinuousLinearMap.fst ℝ ℝ ℝ -
          (p.c * p.ξ * p.pestFreeDensity) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, p.pestFreeDensity) := by
  set y₀ := p.pestFreeDensity with hy₀
  set D := 1 + p.α * p.ξ with hDdef
  have hD : 1 ≤ D := p.toParams.one_le_one_add_mul
  have hD0 : D ≠ 0 := by linarith
  have hc := p.c_pos
  have hx : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), y₀) :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), y₀) :=
    hasFDerivAt_snd
  have hden : HasFDerivAt (fun z : ℝ × ℝ => D + z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((0 : ℝ), y₀) := hx.const_add D
  -- first component
  have hq : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2 * (D + z.1)⁻¹) ((0 : ℝ), y₀) :=
    hy.differentiableAt.mul
      (hden.differentiableAt.inv (show D + 0 ≠ 0 by rw [add_zero]; exact hD0))
  have h1 := (hx.mul ((hasFDerivAt_const (1 : ℝ) ((0 : ℝ), y₀)).sub (hx.mul_const p.γ⁻¹))).sub
    (hx.mul hq.hasFDerivAt)
  -- the predator's per-capita growth rate, as a function of the pest density
  have hr : HasDerivAt (fun x : ℝ => p.β * (x + p.ξ) / (D + x) - p.δ)
      (p.β * (D - p.ξ) / D ^ 2) 0 := by
    have h₁ : HasDerivAt (fun x : ℝ => x + p.ξ) 1 0 := HasDerivAt.add_const p.ξ (hasDerivAt_id' 0)
    have h₂ : HasDerivAt (fun x : ℝ => D + x) 1 0 := HasDerivAt.const_add D (hasDerivAt_id' 0)
    have h₃ := HasDerivAt.sub_const p.δ
      (HasDerivAt.div (HasDerivAt.const_mul p.β h₁) h₂ (show D + 0 ≠ 0 by rw [add_zero]; exact hD0))
    convert h₃ using 1
    field_simp
    ring
  have hrF := hr.hasFDerivAt.comp ((0 : ℝ), y₀) hx
  have h2 := hy.mul (hrF.sub (hy.const_mul (p.c * p.ξ)))
  have hD1 : 1 + p.α * p.ξ ≠ 0 := by rw [← hDdef]; exact hD0
  have hy₀' : p.c * p.ξ * y₀ = ((p.β - p.δ * p.α) * p.ξ - p.δ) / (1 + p.α * p.ξ) := by
    have hξ0 := hξ.ne'
    have hc0 := hc.ne'
    rw [hy₀]
    unfold pestFreeDensity
    field_simp
  have heq : p.β * p.ξ / D - p.δ - p.c * p.ξ * y₀ = 0 := by
    have key : p.β * p.ξ / (1 + p.α * p.ξ) -
        ((p.β - p.δ * p.α) * p.ξ - p.δ) / (1 + p.α * p.ξ) = p.δ := by
      rw [← sub_div, div_eq_iff hD1]
      ring
    rw [hy₀', hDdef]
    linarith
  have hfield : p.field = fun z : ℝ × ℝ =>
      (z.1 * (1 - z.1 * p.γ⁻¹) - z.1 * (z.2 * (D + z.1)⁻¹),
        z.2 * ((fun x : ℝ => p.β * (x + p.ξ) / (D + x) - p.δ) z.1 - p.c * p.ξ * z.2)) := by
    funext z
    ext
    · rw [field_fst]
      ring
    · rw [field_snd]
      simp only [AdditionalFoodPredatorPest.Params.predatorRate, hDdef]
  rw [hfield]
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨u, v⟩ := w
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp only [ContinuousLinearMap.prod_apply, Pi.sub_apply, Function.comp_apply, zero_add,
      add_zero, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      ContinuousLinearMap.coe_snd']
    rw [heq]
    ring

/-! ### Linearization at the pest-free state -/

-- A lower-triangular linear map `(u, v) ↦ (a u, k u + b v)` of `ℝ × ℝ` has eigenvalues exactly `a`
-- and `b`.
private theorem hasEigenvalue_iff_of_apply {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {a k b : ℝ}
    (hL : ∀ u v, L (u, v) = (a * u, k * u + b * v)) (μ : ℝ) :
    Module.End.HasEigenvalue (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ ↔ μ = a ∨ μ = b := by
  have hvec : ∀ w : ℝ × ℝ, w ≠ 0 → L w = μ • w → Module.End.HasEigenvalue
      (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ := fun w hw h =>
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 h, hw⟩)
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, hw⟩ := h.exists_hasEigenvector
    have h1 := Module.End.mem_eigenspace_iff.1 (Module.End.hasEigenvector_iff.1 hw).1
    have h0 := (Module.End.hasEigenvector_iff.1 hw).2
    rw [ContinuousLinearMap.coe_coe, hL, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul,
      smul_eq_mul] at h1
    by_cases hu : u = 0
    · subst hu
      have hv : v ≠ 0 := fun hv => h0 (by rw [hv]; rfl)
      right
      exact (mul_right_cancel₀ hv (by linarith [h1.2])).symm
    · left
      exact (mul_right_cancel₀ hu h1.1).symm
  · rintro (h | h)
    · by_cases hab : a = b
      · refine hvec (0, 1) (by simp) ?_
        rw [hL, h, hab]
        ext <;> simp
      · refine hvec (a - b, k) (fun h0 => hab (sub_eq_zero.1 (congrArg Prod.fst h0))) ?_
        rw [hL, h]
        refine Prod.ext (by simp) ?_
        simp only [Prod.smul_mk, smul_eq_mul]
        ring
    · refine hvec (0, 1) (by simp) ?_
      rw [hL, h]
      ext <;> simp

-- The map `(Fin 2 → ℝ) → ℝ × ℝ`, `v ↦ (v 0, v 1)`, preserves the sup norms.
private theorem norm_finTwoArrow_symm (w : ℝ × ℝ) :
    ‖(ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm w‖ = ‖w‖ := by
  rw [ContinuousLinearEquiv.finTwoArrow_symm_apply, Prod.norm_def]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i <;> simp
  · exact max_le (by simpa using norm_le_pi_norm ![w.1, w.2] 0)
      (by simpa using norm_le_pi_norm ![w.1, w.2] 1)

-- Lyapunov's indirect method on `ℝ × ℝ` (sup norm): a zero `z₀` of `F` at which `F` has derivative
-- `(u, v) ↦ (a u + b v, c u + d v)`, with `!![a, b; c, d]` Hurwitz, is locally exponentially
-- stable. Transported from `MathlibExt.Analysis.ODE.LinearizedStability` on `Fin 2 → ℝ`.
private theorem isLocallyExponentiallyStable_of_hasFDerivAt {F : ℝ × ℝ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {a b c d : ℝ} (hF : F z₀ = 0) (hL : HasFDerivAt F L z₀)
    (hLapp : ∀ u v, L (u, v) = (a * u + b * v, c * u + d * v))
    (hH : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz) :
    IsLocallyExponentiallyStable F z₀ := by
  set e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  set G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w => e.symm (F (e w)) with hGdef
  have hG0 : G (e.symm z₀) = 0 := by simp [hGdef, hF]
  have hGL : HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.toLin' !![a, b; c, d]))
      (e.symm z₀) := by
    have hL' : HasFDerivAt F L (e (e.symm z₀)) := by rwa [e.apply_symm_apply]
    have h1 := hL'.comp (e.symm z₀) e.hasFDerivAt
    have h2 := (e.symm : ℝ × ℝ →L[ℝ] Fin 2 → ℝ).hasFDerivAt.comp (e.symm z₀) h1
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => funext fun i => ?_)
    fin_cases i <;> simp [e, hLapp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hG0 hGL hH
  refine ⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => ?_⟩
  have hn : ∀ s, ‖e.symm (x s) - e.symm z₀‖ = ‖x s - z₀‖ := fun s => by
    rw [← map_sub, norm_finTwoArrow_symm]
  have hxG : ∀ s, 0 ≤ s → HasDerivAt (fun s => e.symm (x s)) (G (e.symm (x s))) s := by
    intro s hs
    have := (e.symm : ℝ × ℝ →L[ℝ] Fin 2 → ℝ).hasFDerivAt.comp_hasDerivAt s (hx s hs)
    have hGx : G (e.symm (x s)) = e.symm (F (x s)) := by simp [hGdef]
    rw [hGx]
    exact this
  have := hdec (fun s => e.symm (x s)) hxG (by rw [hn]; exact hx0) t ht
  rwa [hn, hn] at this

-- At the pest-free state, the derivative of the field is
-- `(u, v) ↦ ((1 - y*/(1 + α ξ)) u, β (1 + α ξ - ξ) y*/(1 + α ξ)² u - c ξ y* v)`, with eigenvalues
-- `1 - y*/(1 + α ξ)` and `-c ξ y*`.
theorem pestFree_linearization (hξ : 0 < p.ξ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt p.field L (0, p.pestFreeDensity) ∧
      (∀ u v, L (u, v) = ((1 - p.pestFreeDensity / (1 + p.α * p.ξ)) * u,
        p.β * (1 + p.α * p.ξ - p.ξ) * p.pestFreeDensity / (1 + p.α * p.ξ) ^ 2 * u -
          p.c * p.ξ * p.pestFreeDensity * v)) ∧
      ∀ μ, Module.End.HasEigenvalue (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ ↔
        μ = 1 - p.pestFreeDensity / (1 + p.α * p.ξ) ∨ μ = -(p.c * p.ξ * p.pestFreeDensity) := by
  refine ⟨_, p.hasFDerivAt_field_pestFree hξ, fun u v => by simp, fun μ =>
    hasEigenvalue_iff_of_apply
      (k := p.β * (1 + p.α * p.ξ - p.ξ) * p.pestFreeDensity / (1 + p.α * p.ξ) ^ 2)
      (fun u v => ?_) μ⟩
  refine Prod.ext (by simp) ?_
  simp
  ring

theorem isLocallyExponentiallyStable_pestFree (hξ : 0 < p.ξ)
    (hv : 0 < (p.β - p.δ * p.α) * p.ξ - p.δ) (hc : p.c < p.c₃) :
    IsLocallyExponentiallyStable p.field (0, p.pestFreeDensity) := by
  have hpos := p.pestFreeDensity_pos hξ hv
  have hl₁ := (p.one_sub_pestFreeDensity_div_neg_iff hξ).2 hc
  have hl₂ : -(p.c * p.ξ * p.pestFreeDensity) < 0 := by
    have := mul_pos (mul_pos p.c_pos hξ) hpos
    linarith
  refine isLocallyExponentiallyStable_of_hasFDerivAt (p.field_pestFree hξ)
    (p.hasFDerivAt_field_pestFree hξ) (a := 1 - p.pestFreeDensity / (1 + p.α * p.ξ)) (b := 0)
    (c := p.β * (1 + p.α * p.ξ - p.ξ) * p.pestFreeDensity / (1 + p.α * p.ξ) ^ 2)
    (d := -(p.c * p.ξ * p.pestFreeDensity)) (fun u v => ?_) ?_
  · ext <;> simp
    ring
  · have hlow : (!![1 - p.pestFreeDensity / (1 + p.α * p.ξ), 0;
        p.β * (1 + p.α * p.ξ - p.ξ) * p.pestFreeDensity / (1 + p.α * p.ξ) ^ 2,
        -(p.c * p.ξ * p.pestFreeDensity)] : Matrix (Fin 2) (Fin 2) ℝ).IsLowerTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · simp
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    rw [hlow.isHurwitz_iff]
    intro i
    fin_cases i
    · simpa using hl₁
    · simpa using hl₂

/-! ### Interior equilibria and the cubic -/

theorem pestNullcline_pos {x : ℝ} (hx : 0 < x) (hxγ : x < p.γ) : 0 < p.pestNullcline x := by
  have hD := p.toParams.one_le_one_add_mul
  have : 0 < 1 - x / p.γ := by rw [sub_pos, div_lt_one p.γ_pos]; exact hxγ
  exact mul_pos this (by linarith)

-- For `x, y > 0`, `(x, y)` is a zero of the field exactly when `x < γ`, `y = f(x)` and `P(x) = 0`.
theorem field_eq_zero_iff (hξ : 0 < p.ξ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    p.field (x, y) = 0 ↔ x < p.γ ∧ y = p.pestNullcline x ∧ p.cubic.eval x = 0 := by
  have hD := p.toParams.one_le_one_add_mul
  have hDx : 0 < 1 + p.α * p.ξ + x := by linarith
  have hγ := p.γ_pos
  have hcξ : 0 < p.c * p.ξ := mul_pos p.c_pos hξ
  have hDx0 : 1 + p.α * p.ξ + x ≠ 0 := hDx.ne'
  have e1 : (p.field (x, y)).1 = x * (p.pestNullcline x - y) / (1 + p.α * p.ξ + x) := by
    rw [field_fst]
    simp only [pestNullcline]
    field_simp
  have e2 : (p.field (x, y)).2 = y * (p.β * (x + p.ξ) - p.δ * (1 + p.α * p.ξ + x) -
      p.c * p.ξ * y * (1 + p.α * p.ξ + x)) / (1 + p.α * p.ξ + x) := by
    rw [field_snd, eq_div_iff hDx0]
    simp only [AdditionalFoodPredatorPest.Params.predatorRate]
    have hc : p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) * (1 + p.α * p.ξ + x) = p.β * (x + p.ξ) :=
      div_mul_cancel₀ _ hDx0
    linear_combination y * hc
  have e3 : p.cubic.eval x = p.γ * (p.c * p.ξ * p.pestNullcline x * (1 + p.α * p.ξ + x) -
      (p.β * (x + p.ξ) - p.δ * (1 + p.α * p.ξ + x))) := by
    rw [eval_cubic]
    simp only [pestNullcline]
    field_simp
  have hzero : p.field (x, y) = 0 ↔ (p.field (x, y)).1 = 0 ∧ (p.field (x, y)).2 = 0 :=
    Prod.ext_iff
  rw [hzero, e1, e2, e3, div_eq_zero_iff, div_eq_zero_iff, mul_eq_zero, mul_eq_zero,
    mul_eq_zero]
  simp only [hx.ne', hy.ne', hDx.ne', hγ.ne', false_or, or_false, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hfy : y = p.pestNullcline x := by linarith
    subst hfy
    refine ⟨?_, rfl, by linarith⟩
    by_contra hcon
    push Not at hcon
    have : 1 - x / p.γ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hγ]; linarith
    have hf : p.pestNullcline x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hDx.le
    linarith
  · rintro ⟨-, h1, h2⟩
    subst h1
    constructor <;> linarith

-- The interior equilibria are the points `(x, f(x))` with `x` a root of the cubic in `(0, γ)`.
theorem interiorEquilibria_eq (hξ : 0 < p.ξ) :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0} =
      (fun x => (x, p.pestNullcline x)) '' {x | 0 < x ∧ x < p.γ ∧ p.cubic.eval x = 0} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, h⟩
    obtain ⟨hxγ, hyf, hP⟩ := (p.field_eq_zero_iff hξ hx hy).1 h
    exact ⟨x, ⟨hx, hxγ, hP⟩, rfl, hyf.symm⟩
  · rintro ⟨x', ⟨hx, hxγ, hP⟩, rfl, rfl⟩
    have hy := p.pestNullcline_pos hx hxγ
    exact ⟨hx, hy, (p.field_eq_zero_iff hξ hx hy).2 ⟨hxγ, rfl, hP⟩⟩

theorem eval_cubic_zero (hξ : 0 < p.ξ) :
    p.cubic.eval 0 = p.γ * p.ξ * (1 + p.α * p.ξ) ^ 2 * (p.c - p.c₃) := by
  have hD := p.toParams.one_le_one_add_mul
  have h3 : p.c₃ * (p.ξ * (1 + p.α * p.ξ) ^ 2) = (p.β - p.δ * p.α) * p.ξ - p.δ :=
    div_mul_cancel₀ _ (by positivity)
  rw [eval_cubic]
  linear_combination p.γ * h3

theorem eval_cubic_γ : p.cubic.eval p.γ =
    -(p.γ * ((p.β - p.δ * p.α) * p.ξ - p.δ + p.γ * (p.β - p.δ))) := by
  rw [eval_cubic]
  ring

theorem eval_cubic' (x : ℝ) : p.cubic.eval x =
    -(p.c * p.ξ) * x ^ 3 + p.c * p.ξ * (p.γ - 2 * (1 + p.α * p.ξ)) * x ^ 2 +
      (p.c * p.ξ * (2 * p.γ * (1 + p.α * p.ξ) - (1 + p.α * p.ξ) ^ 2) - p.γ * (p.β - p.δ)) * x +
      (p.c * p.ξ * p.γ * (1 + p.α * p.ξ) ^ 2 - p.γ * (p.β * p.ξ - p.δ * (1 + p.α * p.ξ))) := by
  rw [eval_cubic]
  ring

-- A real cubic with negative leading coefficient and negative value at `0` has at most two
-- positive roots: if `r₁ ≠ r₂` are positive roots, its third root is negative.
private theorem cubic_root_dichotomy {a b c d r₁ r₂ x : ℝ} (ha : a < 0) (hd : d < 0)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂)
    (h₁ : a * r₁ ^ 3 + b * r₁ ^ 2 + c * r₁ + d = 0)
    (h₂ : a * r₂ ^ 3 + b * r₂ ^ 2 + c * r₂ + d = 0)
    (hx : 0 < x) (h : a * x ^ 3 + b * x ^ 2 + c * x + d = 0) : x = r₁ ∨ x = r₂ := by
  have hq : a * r₂ ^ 2 + (a * r₁ + b) * r₂ + (a * r₁ ^ 2 + b * r₁ + c) = 0 := by
    have : (r₂ - r₁) * (a * r₂ ^ 2 + (a * r₁ + b) * r₂ + (a * r₁ ^ 2 + b * r₁ + c)) = 0 := by
      linear_combination h₂ - h₁
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)
  have hf : ∀ y, a * y ^ 3 + b * y ^ 2 + c * y + d =
      (y - r₁) * (y - r₂) * (a * y + a * (r₁ + r₂) + b) :=
    fun y => by linear_combination h₁ + (y - r₁) * hq
  have hL0 : a * (r₁ + r₂) + b < 0 := by
    have h0 := hf 0
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (mul_pos hr₁ hr₂).le hcon]
  by_contra hcon
  push Not at hcon
  have hx' := hf x
  rw [h] at hx'
  have hlin : a * x + a * (r₁ + r₂) + b = 0 := by
    rcases mul_eq_zero.1 hx'.symm with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd (sub_eq_zero.1 h'') hcon.1
      · exact absurd (sub_eq_zero.1 h'') hcon.2
    · exact h'
  nlinarith [mul_neg_of_neg_of_pos ha hx]

-- If `ξ > 0`, `(β - δ α) ξ - δ > 0` and `δ < β` (consequences of the standing hypotheses), and
-- the cubic is negative at `0` and positive at some `s ∈ (0, γ)`, there are exactly two interior
-- equilibria.
theorem ncard_interiorEquilibria_eq_two (hξ : 0 < p.ξ) (hv : 0 < (p.β - p.δ * p.α) * p.ξ - p.δ)
    (hβδ : p.δ < p.β) (h0 : p.cubic.eval 0 < 0) {s : ℝ} (hs : 0 < s) (hsγ : s < p.γ)
    (hPs : 0 < p.cubic.eval s) :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0}.ncard = 2 := by
  have hcont : Continuous fun x => p.cubic.eval x := p.cubic.continuous
  obtain ⟨r₁, ⟨hr₁0, hr₁s⟩, hr₁⟩ : ∃ r₁ ∈ Ioo 0 s, p.cubic.eval r₁ = 0 :=
    intermediate_value_Ioo hs.le hcont.continuousOn ⟨h0, hPs⟩
  have hPγ : p.cubic.eval p.γ < 0 := by
    rw [eval_cubic_γ]
    have := p.γ_pos
    have : 0 < (p.β - p.δ * p.α) * p.ξ - p.δ + p.γ * (p.β - p.δ) := by nlinarith
    nlinarith
  obtain ⟨r₂, ⟨hr₂s, hr₂γ⟩, hr₂⟩ : ∃ r₂ ∈ Ioo s p.γ, p.cubic.eval r₂ = 0 :=
    intermediate_value_Ioo' hsγ.le hcont.continuousOn ⟨hPγ, hPs⟩
  have hlt : r₁ < r₂ := hr₁s.trans hr₂s
  have hroots : ∀ x, (0 < x ∧ x < p.γ ∧ p.cubic.eval x = 0) ↔ x = r₁ ∨ x = r₂ := by
    intro x
    constructor
    · rintro ⟨hx, -, hPx⟩
      rw [eval_cubic'] at h0 hr₁ hr₂ hPx
      have hd : p.c * p.ξ * p.γ * (1 + p.α * p.ξ) ^ 2 -
          p.γ * (p.β * p.ξ - p.δ * (1 + p.α * p.ξ)) < 0 := by simpa using h0
      exact cubic_root_dichotomy (by nlinarith [mul_pos p.c_pos hξ]) hd hr₁0 (hr₁0.trans hlt)
        hlt.ne hr₁ hr₂ hx hPx
    · rintro (rfl | rfl)
      · exact ⟨hr₁0, hr₁s.trans hsγ, hr₁⟩
      · exact ⟨hs.trans hr₂s, hr₂γ, hr₂⟩
  have hset : {x | 0 < x ∧ x < p.γ ∧ p.cubic.eval x = 0} = {r₁, r₂} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    exact hroots x
  rw [p.interiorEquilibria_eq hξ,
    Set.ncard_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), hset,
    Set.ncard_pair hlt.ne]

-- A real cubic with negative leading coefficient, positive at `0` and negative at `γ > 0`, has one
-- or three roots in `(0, γ)`, counted with multiplicity.
private theorem card_roots_filter_eq_one_or_three {a b c d γ : ℝ} (ha : a < 0) (hγ : 0 < γ)
    (hd : 0 < d) (hPγ : a * γ ^ 3 + b * γ ^ 2 + c * γ + d < 0) :
    ((C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).roots.filter (fun x => 0 < x ∧ x < γ)).card =
        1 ∨
      ((C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).roots.filter (fun x => 0 < x ∧ x < γ)).card =
        3 := by
  set P : ℝ[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d with hP
  have hev : ∀ x, P.eval x = a * x ^ 3 + b * x ^ 2 + c * x + d := fun x => by simp [hP]
  obtain ⟨r₁, ⟨hr₁0, hr₁γ⟩, hr₁'⟩ : ∃ r₁ ∈ Ioo 0 γ, P.eval r₁ = 0 :=
    intermediate_value_Ioo' hγ.le P.continuous.continuousOn
      ⟨by rw [hev]; exact hPγ, by rw [hev]; simpa using hd⟩
  have hr₁ := hr₁'
  rw [hev] at hr₁
  have hmem₁ : 0 < r₁ ∧ r₁ < γ := ⟨hr₁0, hr₁γ⟩
  by_cases hQ : ∃ r₂, a * r₂ ^ 2 + (a * r₁ + b) * r₂ + (a * r₁ ^ 2 + b * r₁ + c) = 0
  · obtain ⟨r₂, hr₂⟩ := hQ
    set r₃ := -(r₁ + r₂) - b / a with hr₃
    have hfac : ∀ x, a * x ^ 3 + b * x ^ 2 + c * x + d = a * (x - r₁) * (x - r₂) * (x - r₃) := by
      intro x
      have h1 : a * x ^ 3 + b * x ^ 2 + c * x + d =
          (x - r₁) * (x - r₂) * (a * x + a * (r₁ + r₂) + b) := by
        linear_combination hr₁ + (x - r₁) * hr₂
      have hab : a * (b / a) = b := by
        have ha0 := ha.ne
        field_simp
      have h2 : a * (x - r₃) = a * x + a * (r₁ + r₂) + b := by
        rw [hr₃]
        linear_combination hab
      rw [h1, ← h2]
      ring
    have hPeq : P = C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) :=
      Polynomial.funext fun x => by
        rw [hev, hfac]
        simp
        ring
    have hroots : P.roots = {r₁} + {r₂} + {r₃} := by
      rw [hPeq, roots_C_mul _ ha.ne, roots_mul, roots_mul, roots_X_sub_C, roots_X_sub_C,
        roots_X_sub_C]
      · exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      · exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
          (X_sub_C_ne_zero _)
    -- signs at `0` and at `γ`
    have hA : 0 < -a * r₁ := mul_pos (neg_pos.2 ha) hr₁0
    have hd' : d = -a * r₁ * (r₂ * r₃) := by linear_combination hfac 0
    have hprod : 0 < r₂ * r₃ := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le hcon]
    have hB : a * (γ - r₁) < 0 := mul_neg_of_neg_of_pos ha (sub_pos.2 hr₁γ)
    have hγ' : a * (γ - r₁) * ((γ - r₂) * (γ - r₃)) < 0 := by
      have := hfac γ
      nlinarith
    have hprod' : 0 < (γ - r₂) * (γ - r₃) := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hB.le hcon]
    by_cases hmem₂ : 0 < r₂ ∧ r₂ < γ
    · have hmem₃ : 0 < r₃ ∧ r₃ < γ := by
        constructor
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hmem₂.1.le hcon]
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hmem₂.2).le (sub_nonpos.2 hcon)]
      right
      simp [hroots, Multiset.filter_singleton, hmem₁, hmem₂, hmem₃]
    · have hmem₃ : ¬ (0 < r₃ ∧ r₃ < γ) := by
        rintro ⟨h3a, h3b⟩
        apply hmem₂
        constructor
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hcon h3a.le]
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon) (sub_pos.2 h3b).le]
      left
      simp [hroots, Multiset.filter_singleton, hmem₁, hmem₂, hmem₃]
  · push Not at hQ
    set Q : ℝ[X] := C a * X ^ 2 + C (a * r₁ + b) * X + C (a * r₁ ^ 2 + b * r₁ + c) with hQdef
    have hQev : ∀ x, Q.eval x = a * x ^ 2 + (a * r₁ + b) * x + (a * r₁ ^ 2 + b * r₁ + c) :=
      fun x => by simp [hQdef]
    have hPeq : P = (X - C r₁) * Q :=
      Polynomial.funext fun x => by
        rw [hev, eval_mul, hQev]
        simp
        linear_combination hr₁
    have hQne : Q ≠ 0 := by
      intro h0
      have := hQev 0
      rw [h0, eval_zero] at this
      exact hQ 0 (by linarith)
    have hQroots : Q.roots = 0 :=
      Multiset.eq_zero_of_forall_notMem fun x hx =>
        hQ x (by rw [← hQev]; exact (mem_roots hQne).1 hx)
    left
    rw [hPeq, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hQne), roots_X_sub_C, hQroots,
      add_zero]
    simp [Multiset.filter_singleton, hmem₁]

-- If `c > c₃*`, the cubic has one or three roots in `(0, γ)`, counted with multiplicity.
theorem card_roots_cubic (hξ : 0 < p.ξ) (hv : 0 < (p.β - p.δ * p.α) * p.ξ - p.δ)
    (hβδ : p.δ < p.β) (hc : p.c₃ < p.c) :
    (p.cubic.roots.filter (fun x => 0 < x ∧ x < p.γ)).card = 1 ∨
      (p.cubic.roots.filter (fun x => 0 < x ∧ x < p.γ)).card = 3 := by
  have hD := p.toParams.one_le_one_add_mul
  have hγ := p.γ_pos
  have h0 : 0 < p.cubic.eval 0 := by
    rw [p.eval_cubic_zero hξ]
    have := sub_pos.2 hc
    positivity
  have hPγ : p.cubic.eval p.γ < 0 := by
    rw [eval_cubic_γ]
    have : 0 < (p.β - p.δ * p.α) * p.ξ - p.δ + p.γ * (p.β - p.δ) := by nlinarith
    nlinarith
  rw [eval_cubic'] at h0 hPγ
  rw [cubic_eq]
  exact card_roots_filter_eq_one_or_three (by nlinarith [mul_pos p.c_pos hξ]) hγ
    (by simpa using h0) hPγ

-- For `ξ > 0`, under `c < c₃*`, `ξ < 1 + α ξ` and either `γ ≤ 1 + α ξ` or `c` below the third
-- bound of `c₁*`, the cubic is negative on `[0, γ]`: the predator nullcline lies above the pest
-- nullcline.
theorem eval_cubic_neg (hξ : 0 < p.ξ) (hξD : p.ξ < 1 + p.α * p.ξ) (hc : p.c < p.c₃)
    (hγc : p.γ ≤ 1 + p.α * p.ξ ∨ p.c < p.slopeBound) {x : ℝ} (hx : 0 ≤ x) (hxγ : x ≤ p.γ) :
    p.cubic.eval x < 0 := by
  set D := 1 + p.α * p.ξ with hDdef
  have hD : 1 ≤ D := p.toParams.one_le_one_add_mul
  have hγ0 := p.γ_pos
  have hβ := p.β_pos
  have hcξ : 0 < p.c * p.ξ := mul_pos p.c_pos hξ
  set g : ℝ → ℝ := fun x => (p.β * (x + p.ξ) / (D + x) - p.δ) / (p.c * p.ξ) with hg
  set f : ℝ → ℝ := fun x => (1 - x / p.γ) * (D + x) with hf
  have hP : ∀ x, 0 ≤ x → p.cubic.eval x = p.c * p.ξ * p.γ * (D + x) * (f x - g x) := by
    intro x hx
    have hDx : D + x ≠ 0 := by linarith
    have h1 : p.β * (x + p.ξ) / (D + x) * (D + x) = p.β * (x + p.ξ) := div_mul_cancel₀ _ hDx
    have h2 : x / p.γ * p.γ = x := div_mul_cancel₀ _ hγ0.ne'
    have h3 : (p.β * (x + p.ξ) / (D + x) - p.δ) / (p.c * p.ξ) * (p.c * p.ξ) =
        p.β * (x + p.ξ) / (D + x) - p.δ := div_mul_cancel₀ _ hcξ.ne'
    rw [eval_cubic, ← hDdef]
    simp only [hf, hg]
    linear_combination (p.c * p.ξ * (D + x) ^ 2) * h2 + (p.γ * (D + x)) * h3 + p.γ * h1
  have hg0 : D < g 0 := by
    have h1 := (p.one_sub_pestFreeDensity_div_neg_iff hξ).2 hc
    rw [sub_neg, one_lt_div (by linarith)] at h1
    have hgy : g 0 = p.pestFreeDensity := by
      have hD0 : D ≠ 0 := by linarith
      have hb : p.β * p.ξ / D * D = p.β * p.ξ := div_mul_cancel₀ _ hD0
      simp only [hg, zero_add, add_zero]
      unfold pestFreeDensity
      rw [← hDdef, div_eq_div_iff hcξ.ne' (mul_pos hcξ (by linarith)).ne']
      linear_combination (p.c * p.ξ) * hb - (p.c * p.ξ * p.δ) * hDdef
    rw [hgy]
    exact h1
  have hgdiff : ∀ s t, 0 ≤ s → 0 ≤ t →
      g t - g s = p.β * (D - p.ξ) * (t - s) / (p.c * p.ξ * (D + s) * (D + t)) := by
    intro s t hs ht
    have hDs : D + s ≠ 0 := by linarith
    have hDt : D + t ≠ 0 := by linarith
    simp only [hg]
    field_simp
    ring
  have hgmono : ∀ s t, 0 ≤ s → s ≤ t → g s ≤ g t := by
    intro s t hs hst
    have := hgdiff s t hs (hs.trans hst)
    have : 0 ≤ p.β * (D - p.ξ) * (t - s) / (p.c * p.ξ * (D + s) * (D + t)) := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
      · have : 0 < D + s := by linarith
        have : 0 < D + t := by linarith
        positivity
    linarith
  have hfle : ∀ x, 0 ≤ x → f x ≤ D + x * ((p.γ - D) / p.γ) := by
    intro x hx
    have heq : f x = D + x * ((p.γ - D) / p.γ) - x ^ 2 / p.γ := by
      simp only [hf]
      field_simp
      ring
    have : 0 ≤ x ^ 2 / p.γ := by positivity
    linarith
  rw [hP x hx]
  have hDx : 0 < D + x := by linarith
  suffices hfg : f x < g x by
    have := mul_pos (mul_pos hcξ hγ0) hDx
    nlinarith
  by_cases hγD : p.γ ≤ D
  · have h2 : x * ((p.γ - D) / p.γ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ0.le)
    linarith [hfle x hx, hgmono 0 x le_rfl hx]
  · push Not at hγD
    have hs := hγc.resolve_left (not_le.2 hγD)
    set m := (p.γ - D) / 2 with hm
    have hm0 : 0 < m := by rw [hm]; linarith
    set S := 4 * p.β * (D - p.ξ) / (p.c * p.ξ * (D + p.γ) ^ 2) with hS
    have hslope : (p.γ - D) / p.γ < S := by
      have key : p.slopeBound = 4 * p.β * (D - p.ξ) * p.γ / (p.ξ * (D + p.γ) ^ 2 * (p.γ - D)) := by
        have hγD' : p.γ - D ≠ 0 := by linarith
        unfold slopeBound
        rw [← hDdef]
        field_simp
      have hγD0 : 0 < p.γ - D := by linarith
      rw [key, lt_div_iff₀ (by positivity)] at hs
      rw [hS, div_lt_div_iff₀ hγ0 (by positivity)]
      nlinarith
    have hcase : ∀ y, 0 ≤ y → y ≤ m → f y < g y := by
      intro y hy hym
      have hDy : 0 < D + y := by linarith
      have hgy : g 0 + y * S ≤ g y := by
        have h1 := hgdiff 0 y le_rfl hy
        have h2 : y * S ≤ p.β * (D - p.ξ) * (y - 0) / (p.c * p.ξ * (D + 0) * (D + y)) := by
          rw [hS, mul_div_assoc', sub_zero, add_zero]
          rw [show y * (4 * p.β * (D - p.ξ)) = 4 * (p.β * (D - p.ξ) * y) by ring,
            show p.β * (D - p.ξ) * y / (p.c * p.ξ * D * (D + y)) =
              4 * (p.β * (D - p.ξ) * y) / (4 * (p.c * p.ξ * D * (D + y))) by
                field_simp]
          apply div_le_div_of_nonneg_left
          · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hβ.le (by linarith)) hy)
          · positivity
          · have : D * (D + y) ≤ (D + p.γ) ^ 2 / 4 := by nlinarith
            nlinarith
        linarith
      have h3 := hfle y hy
      have h4 : y * ((p.γ - D) / p.γ) ≤ y * S := mul_le_mul_of_nonneg_left hslope.le hy
      linarith
    by_cases hxm : x ≤ m
    · exact hcase x hx hxm
    · push Not at hxm
      have h1 := hcase m hm0.le le_rfl
      have h2 : f x ≤ f m := by
        have : f m - f x = (x - m) ^ 2 / p.γ := by
          simp only [hf, hm]
          field_simp
          ring
        have : 0 ≤ (x - m) ^ 2 / p.γ := by positivity
        linarith
      have h3 := hgmono m x hm0.le hxm.le
      linarith

-- Under the same hypotheses there is no interior equilibrium.
theorem interiorEquilibria_eq_empty (hξ : 0 < p.ξ) (hξD : p.ξ < 1 + p.α * p.ξ) (hc : p.c < p.c₃)
    (hγc : p.γ ≤ 1 + p.α * p.ξ ∨ p.c < p.slopeBound) :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0} = ∅ := by
  rw [p.interiorEquilibria_eq hξ, Set.image_eq_empty]
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hx hxγ hP
  exact (p.eval_cubic_neg hξ hξD hc hγc hx.le hxγ.le).ne hP

/-! ### Three parameter sets from the page -/

-- `α = 1/10`, `β = 2`, `δ = 1/5`, `ξ = 1`, `γ = 13/10`, `c = 3677/2500`: the standing hypotheses
-- hold, `γ > 1 + α ξ`, `c` lies below `c₂*`, `c₃*` and the third bound printed without the
-- square, but above the squared one, and there are exactly two interior equilibria.
theorem example_unsquared_bound (hα : p.α = 1 / 10) (hβ : p.β = 2) (hδ : p.δ = 1 / 5)
    (hξ : p.ξ = 1) (hγ : p.γ = 13 / 10) (hc : p.c = 3677 / 2500) :
    (p.α < 1 ∧ p.δ * p.α < p.β ∧ p.δ / (p.β - p.δ * p.α) < p.ξ ∧ p.ξ < 1 / (1 - p.α)) ∧
      1 + p.α * p.ξ < p.γ ∧
      p.c < min (min p.c₂ p.c₃) (4 * p.β / p.ξ * ((1 + p.α * p.ξ - p.ξ) / (1 + p.α * p.ξ + p.γ)) *
        (p.γ / (p.γ - (1 + p.α * p.ξ)))) ∧
      p.slopeBound < p.c ∧
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0}.ncard = 2 := by
  refine ⟨by simp only [hα, hβ, hδ, hξ]; norm_num, by simp only [hα, hξ, hγ]; norm_num,
    by simp only [c₂, c₃, hα, hβ, hδ, hξ, hγ, hc]; norm_num,
    by simp only [slopeBound, hα, hβ, hξ, hγ, hc]; norm_num, ?_⟩
  refine p.ncard_interiorEquilibria_eq_two (by rw [hξ]; norm_num)
    (by simp only [hα, hβ, hδ, hξ]; norm_num) (by rw [hβ, hδ]; norm_num)
    (by simp only [eval_cubic, hα, hβ, hδ, hξ, hγ, hc]; norm_num) (s := 1 / 40) (by norm_num)
    (by rw [hγ]; norm_num) (by simp only [eval_cubic, hα, hβ, hδ, hξ, hγ, hc]; norm_num)

-- `α = 1/10`, `β = 2`, `δ = 1/5`, `ξ = 1`, `c = 1`, any `γ`: the standing hypotheses hold,
-- `c > 1 / (2 ξ (1 + α ξ))` but `c < c₃* = 178/121`, `y* = 89/55 > 1 + α ξ`, and the pest-free
-- state is a stable node, with eigenvalues `-57/121` and `-89/55`, and locally exponentially
-- stable.
theorem example_stable_node (hα : p.α = 1 / 10) (hβ : p.β = 2) (hδ : p.δ = 1 / 5)
    (hξ : p.ξ = 1) (hc : p.c = 1) :
    (p.α < 1 ∧ p.δ * p.α < p.β ∧ p.δ / (p.β - p.δ * p.α) < p.ξ ∧ p.ξ < 1 / (1 - p.α)) ∧
      1 / (2 * p.ξ * (1 + p.α * p.ξ)) < p.c ∧ p.c < p.c₃ ∧ p.c₃ = 178 / 121 ∧
      p.pestFreeDensity = 89 / 55 ∧ 1 + p.α * p.ξ < p.pestFreeDensity ∧
      (∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt p.field L (0, p.pestFreeDensity) ∧
        ∀ μ, Module.End.HasEigenvalue (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ ↔
          μ = -57 / 121 ∨ μ = -89 / 55) ∧
      IsLocallyExponentiallyStable p.field (0, p.pestFreeDensity) := by
  have hy : p.pestFreeDensity = 89 / 55 := by
    simp only [pestFreeDensity, hα, hβ, hδ, hξ, hc]; norm_num
  have hc₃ : p.c₃ = 178 / 121 := by simp only [c₃, hα, hβ, hδ, hξ]; norm_num
  have hξ0 : 0 < p.ξ := by rw [hξ]; norm_num
  obtain ⟨L, hL, -, hLμ⟩ := p.pestFree_linearization hξ0
  refine ⟨by simp only [hα, hβ, hδ, hξ]; norm_num, by simp only [hα, hξ, hc]; norm_num,
    by rw [hc₃, hc]; norm_num, hc₃, hy, by rw [hy, hα, hξ]; norm_num, ⟨L, hL, fun μ => ?_⟩,
    p.isLocallyExponentiallyStable_pestFree hξ0 (by simp only [hα, hβ, hδ, hξ]; norm_num)
      (by rw [hc₃, hc]; norm_num)⟩
  rw [hLμ, hy, hα, hξ, hc]
  norm_num

-- `α = 1/10`, `β = 2`, `δ = 1/5`, `ξ = 1`, `γ = 1/2`, `c = 36/25`: the standing hypotheses hold,
-- `c₂* = 45/32 < c < c₃*`, and there is no interior equilibrium.
theorem example_no_interior (hα : p.α = 1 / 10) (hβ : p.β = 2) (hδ : p.δ = 1 / 5)
    (hξ : p.ξ = 1) (hγ : p.γ = 1 / 2) (hc : p.c = 36 / 25) :
    (p.α < 1 ∧ p.δ * p.α < p.β ∧ p.δ / (p.β - p.δ * p.α) < p.ξ ∧ p.ξ < 1 / (1 - p.α)) ∧
      p.c₂ = 45 / 32 ∧ p.c₂ < p.c ∧ p.c < p.c₃ ∧
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0} = ∅ := by
  have hc₂ : p.c₂ = 45 / 32 := by simp only [c₂, hα, hβ, hδ, hξ, hγ]; norm_num
  have hc₃ : p.c < p.c₃ := by simp only [c₃, hα, hβ, hδ, hξ, hc]; norm_num
  refine ⟨by simp only [hα, hβ, hδ, hξ]; norm_num, hc₂, by rw [hc₂, hc]; norm_num, hc₃, ?_⟩
  exact p.interiorEquilibria_eq_empty (by rw [hξ]; norm_num) (by rw [hα, hξ]; norm_num) hc₃
    (Or.inl (by rw [hγ, hα, hξ]; norm_num))

end Params

open Params

/-- **Positivity and bounds of solutions of the additional-food model with competition.** Let
`ξ > 0`, and let `(x, y)` solve the model on `[0, ∞)` with `x(0) > 0` and `y(0) > 0`. Then for
every `t ≥ 0`, `x(t) > 0`, `y(t) > 0`, `x(t) ≤ max (x(0), γ)` and
`y(t) ≤ max (y(0), max (β ξ / (1 + α ξ) - δ, β - δ) / (c ξ))`. If moreover `ξ ≤ 1 + α ξ` and
`δ < β`, then for every `ε > 0`, eventually `y(t) ≤ (β - δ) / (c ξ) + ε`: in other words
`limsup y ≤ (β - δ) / (c ξ)`.

The source's version: Lemma 3.1 states that every solution from a positive initial condition
stays bounded, under `β - δ α > 0` and `ξ > δ / (β - δ α)`, for `α > 0`; it does not state the
`limsup` bound.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee (2023), arXiv:2208.00153,
Section 3.1, Lemma 3.1 (boundedness, by comparison with logistic equations); the explicit bounds
and the eventual bound `(β - δ) / (c ξ) + ε` are derived here. -/
theorem solution_bounds (p : Params) (hξ : 0 < p.ξ) (z : ℝ → ℝ × ℝ)
    (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    (∀ t, 0 ≤ t → 0 < (z t).1 ∧ 0 < (z t).2 ∧ (z t).1 ≤ max (z 0).1 p.γ ∧
      (z t).2 ≤ max (z 0).2
        (max (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) / (p.c * p.ξ))) ∧
    (p.ξ ≤ 1 + p.α * p.ξ → p.δ < p.β → ∀ ε > 0,
      ∀ᶠ t in atTop, (z t).2 ≤ (p.β - p.δ) / (p.c * p.ξ) + ε) :=
  ⟨fun _ ht => ⟨fst_pos hz h₀₁ ht, snd_pos hz h₀₁ h₀₂ ht, fst_le_max hz h₀₁ h₀₂ ht,
    snd_le_max hξ hz h₀₁ h₀₂ ht⟩,
    fun hξD hβδ _ hε => eventually_snd_le hξ hξD hβδ hz h₀₁ h₀₂ hε⟩

/-- **Competition thresholds in the additional-food predator–pest model.** Write `D = 1 + α ξ`,
`y* = ((β - δ α) ξ - δ) / (c ξ D)`, `f(x) = (1 - x/γ) (D + x)` (the pest nullcline),
`P(x) = c ξ (γ - x) (D + x)² - γ (β (x + ξ) - δ (D + x))` (a cubic),
`c₂* = 4 γ (β - δ) / (ξ (D + γ)²)`, `c₃* = ((β - δ α) ξ - δ) / (ξ D²)` and
`c₁* = min (c₂*, c₃*, (4 β / ξ) ((D - ξ) / (D + γ)²) (γ / (γ - D)))`. Assume the standing
hypotheses `α < 1`, `β > δ α` and `δ / (β - δ α) < ξ < 1 / (1 - α)`. Then:

0. `y* > 0` and `(0, y*)` is an equilibrium (the pest-free state). The field has at `(0, y*)` the
   derivative `(u, v) ↦ ((1 - y*/D) u, β (D - ξ) y*/D² u - c ξ y* v)`, whose eigenvalues are
   exactly `1 - y*/D` and `-c ξ y* < 0`; `1 - y*/D < 0` exactly when `c < c₃*` and
   `1 - y*/D > 0` exactly when `c > c₃*`. The interior equilibria (zeros of the field with
   `x, y > 0`) are the points `(x, f(x))` with `x` a root of `P` in `(0, γ)`.
1. If `c > c₃*`, the pest-free state is a saddle (by 0) and the roots of `P` in `(0, γ)`, counted
   with multiplicity, number one or three.
2. If `c < c₃*`, the pest-free state is locally exponentially stable. If moreover `γ > D` and
   `c₂* < c < c₃*`, there are exactly two interior equilibria.
3. If `γ > D` and `c < c₁*`, there is no interior equilibrium.
4. The page's parameter sets, with `α = 1/10`, `β = 2`, `δ = 1/5` and `ξ = 1`:
   * for `γ = 13/10` and `c = 3677/2500`, the standing hypotheses hold, `γ > D`, `c` lies below
     `c₂*`, `c₃*` and the third bound of `c₁*` printed with `D + γ` in place of `(D + γ)²`, but
     above the third bound of `c₁*`, and there are exactly two interior equilibria;
   * for `c = 1` and any `γ`, `c > 1 / (2 ξ D)` but `c < c₃* = 178/121`, `y* = 89/55 > D`, the
     derivative at `(0, y*)` has eigenvalues exactly `-57/121` and `-89/55`, and the pest-free
     state is locally exponentially stable;
   * for `γ = 1/2` and `c = 36/25`, `c₂* = 45/32 < c < c₃*` and there is no interior
     equilibrium.

Local exponential stability is relative to forward solutions on `[0, ∞)`
(`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`).

The source's version: Theorem 5.5 states item 2's count under `c₂* < c < c₃*` alone, and item
1's count as "one or three interior equilibria"; Theorem 5.6 states, for `c > 1 / (2 ξ D)`
alone, a unique and globally attracting interior equilibrium; Theorem 5.7 states that for
`c < c₁*`, printed with `D + γ` in place of `(D + γ)²` in the third bound, `(0, y*)` is globally
stable with no interior equilibrium; all for `α > 0` under the standing hypotheses. Lemma 4.2
states that `(0, y*)` is a stable node for `c < c₃*` and a saddle for `c > c₃*`. The first and
third parameter sets of item 4 contradict the printed Theorems 5.7 and 5.5; in the second, the
pest-free state is a stable node although `c > 1 / (2 ξ D)`, against the printed Theorem 5.6.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee (2023), arXiv:2208.00153,
Section 4.1 (the Jacobian (5) and Lemma 4.2), Section 4.1.4 (the cubic), Section 5.1
(Theorems 5.5, 5.6 and 5.7); the count with
multiplicity, the hypothesis `γ > D` in items 2 and 3, the square in the third bound of `c₁*`,
the parameter sets of item 4 and the proofs are derived here. -/
theorem competition_thresholds :
    (∀ p : Params, p.α < 1 → p.δ * p.α < p.β → p.δ / (p.β - p.δ * p.α) < p.ξ →
      p.ξ < 1 / (1 - p.α) →
      0 < p.pestFreeDensity ∧ p.field (0, p.pestFreeDensity) = 0 ∧
      (∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt p.field L (0, p.pestFreeDensity) ∧
        (∀ u v, L (u, v) = ((1 - p.pestFreeDensity / (1 + p.α * p.ξ)) * u,
          p.β * (1 + p.α * p.ξ - p.ξ) * p.pestFreeDensity / (1 + p.α * p.ξ) ^ 2 * u -
            p.c * p.ξ * p.pestFreeDensity * v)) ∧
        ∀ μ, Module.End.HasEigenvalue (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ ↔
          μ = 1 - p.pestFreeDensity / (1 + p.α * p.ξ) ∨ μ = -(p.c * p.ξ * p.pestFreeDensity)) ∧
      (1 - p.pestFreeDensity / (1 + p.α * p.ξ) < 0 ↔ p.c < p.c₃) ∧
      (0 < 1 - p.pestFreeDensity / (1 + p.α * p.ξ) ↔ p.c₃ < p.c) ∧
      -(p.c * p.ξ * p.pestFreeDensity) < 0 ∧
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0} =
        (fun x => (x, p.pestNullcline x)) '' {x | 0 < x ∧ x < p.γ ∧ p.cubic.eval x = 0}) ∧
    (∀ p : Params, p.α < 1 → p.δ * p.α < p.β → p.δ / (p.β - p.δ * p.α) < p.ξ →
      p.ξ < 1 / (1 - p.α) → p.c₃ < p.c →
      (p.cubic.roots.filter (fun x => 0 < x ∧ x < p.γ)).card = 1 ∨
        (p.cubic.roots.filter (fun x => 0 < x ∧ x < p.γ)).card = 3) ∧
    (∀ p : Params, p.α < 1 → p.δ * p.α < p.β → p.δ / (p.β - p.δ * p.α) < p.ξ →
      p.ξ < 1 / (1 - p.α) → p.c < p.c₃ →
      IsLocallyExponentiallyStable p.field (0, p.pestFreeDensity)) ∧
    (∀ p : Params, p.α < 1 → p.δ * p.α < p.β → p.δ / (p.β - p.δ * p.α) < p.ξ →
      p.ξ < 1 / (1 - p.α) → 1 + p.α * p.ξ < p.γ → p.c₂ < p.c → p.c < p.c₃ →
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0}.ncard = 2) ∧
    (∀ p : Params, p.α < 1 → p.δ * p.α < p.β → p.δ / (p.β - p.δ * p.α) < p.ξ →
      p.ξ < 1 / (1 - p.α) → 1 + p.α * p.ξ < p.γ → p.c < min (min p.c₂ p.c₃) p.slopeBound →
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0} = ∅) ∧
    (∀ p : Params, p.α = 1 / 10 → p.β = 2 → p.δ = 1 / 5 → p.ξ = 1 → p.γ = 13 / 10 →
      p.c = 3677 / 2500 →
      (p.α < 1 ∧ p.δ * p.α < p.β ∧ p.δ / (p.β - p.δ * p.α) < p.ξ ∧ p.ξ < 1 / (1 - p.α)) ∧
      1 + p.α * p.ξ < p.γ ∧
      p.c < min (min p.c₂ p.c₃) (4 * p.β / p.ξ *
        ((1 + p.α * p.ξ - p.ξ) / (1 + p.α * p.ξ + p.γ)) * (p.γ / (p.γ - (1 + p.α * p.ξ)))) ∧
      p.slopeBound < p.c ∧
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0}.ncard = 2) ∧
    (∀ p : Params, p.α = 1 / 10 → p.β = 2 → p.δ = 1 / 5 → p.ξ = 1 → p.c = 1 →
      (p.α < 1 ∧ p.δ * p.α < p.β ∧ p.δ / (p.β - p.δ * p.α) < p.ξ ∧ p.ξ < 1 / (1 - p.α)) ∧
      1 / (2 * p.ξ * (1 + p.α * p.ξ)) < p.c ∧ p.c < p.c₃ ∧ p.c₃ = 178 / 121 ∧
      p.pestFreeDensity = 89 / 55 ∧ 1 + p.α * p.ξ < p.pestFreeDensity ∧
      (∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt p.field L (0, p.pestFreeDensity) ∧
        ∀ μ, Module.End.HasEigenvalue (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ ↔
          μ = -57 / 121 ∨ μ = -89 / 55) ∧
      IsLocallyExponentiallyStable p.field (0, p.pestFreeDensity)) ∧
    (∀ p : Params, p.α = 1 / 10 → p.β = 2 → p.δ = 1 / 5 → p.ξ = 1 → p.γ = 1 / 2 →
      p.c = 36 / 25 →
      (p.α < 1 ∧ p.δ * p.α < p.β ∧ p.δ / (p.β - p.δ * p.α) < p.ξ ∧ p.ξ < 1 / (1 - p.α)) ∧
      p.c₂ = 45 / 32 ∧ p.c₂ < p.c ∧ p.c < p.c₃ ∧
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ p.field z = 0} = ∅) := by
  refine ⟨fun p hα hβ hξ₁ hξ₂ => ?_, fun p hα hβ hξ₁ hξ₂ hc => ?_,
    fun p hα hβ hξ₁ hξ₂ hc => ?_,
    fun p hα hβ hξ₁ hξ₂ hγ hc₂ hc₃ => ?_, fun p hα hβ hξ₁ hξ₂ hγ hc => ?_,
    fun p => p.example_unsquared_bound, fun p => p.example_stable_node,
    fun p => p.example_no_interior⟩
  · obtain ⟨hξ, hv, -, -⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
    have hpos := p.pestFreeDensity_pos hξ hv
    exact ⟨hpos, p.field_pestFree hξ, p.pestFree_linearization hξ,
      p.one_sub_pestFreeDensity_div_neg_iff hξ, p.one_sub_pestFreeDensity_div_pos_iff hξ,
      by have := mul_pos (mul_pos p.c_pos hξ) hpos; linarith, p.interiorEquilibria_eq hξ⟩
  · obtain ⟨hξ, hv, -, hβδ⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
    exact p.card_roots_cubic hξ hv hβδ hc
  · obtain ⟨hξ, hv, -, -⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
    exact p.isLocallyExponentiallyStable_pestFree hξ hv hc
  · obtain ⟨hξ, hv, hξD, hβδ⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
    have hD := p.toParams.one_le_one_add_mul
    have h0 : p.cubic.eval 0 < 0 := by
      rw [p.eval_cubic_zero hξ]
      have : 0 < p.γ * p.ξ * (1 + p.α * p.ξ) ^ 2 := by have := p.γ_pos; positivity
      nlinarith
    refine p.ncard_interiorEquilibria_eq_two hξ hv hβδ h0 (s := (p.γ - (1 + p.α * p.ξ)) / 2)
      (by linarith) (by linarith) ?_
    have h2 : 4 * p.γ * (p.β - p.δ) < p.c * (p.ξ * (1 + p.α * p.ξ + p.γ) ^ 2) := by
      have := hc₂
      unfold c₂ at this
      have hDγ : 0 < 1 + p.α * p.ξ + p.γ := by have := p.γ_pos; linarith
      rwa [div_lt_iff₀ (by positivity)] at this
    have hid : p.cubic.eval ((p.γ - (1 + p.α * p.ξ)) / 2) =
        (p.γ + (1 + p.α * p.ξ)) / 2 *
          (p.c * p.ξ * ((p.γ + (1 + p.α * p.ξ)) / 2) ^ 2 - p.γ * (p.β - p.δ)) +
          p.γ * p.β * (1 + p.α * p.ξ - p.ξ) := by
      rw [eval_cubic]
      ring
    rw [hid]
    have hS : 0 < (p.γ + (1 + p.α * p.ξ)) / 2 := by have := p.γ_pos; linarith
    have hT : 0 < p.c * p.ξ * ((p.γ + (1 + p.α * p.ξ)) / 2) ^ 2 - p.γ * (p.β - p.δ) := by
      nlinarith
    have hU : 0 < p.γ * p.β * (1 + p.α * p.ξ - p.ξ) :=
      mul_pos (mul_pos p.γ_pos p.β_pos) (by linarith)
    nlinarith [mul_pos hS hT]
  · obtain ⟨hξ, -, hξD, -⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
    exact p.interiorEquilibria_eq_empty hξ hξD
      (hc.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (Or.inr (hc.trans_le (min_le_right _ _)))

end Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition
