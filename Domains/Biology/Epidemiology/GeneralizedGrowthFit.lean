/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted least-squares fitting of the generalized-growth model

The generalized-growth model `C'(t) = r C(t) ^ p` has the parameters `Θ = (r, p)`, with growth
rate `r > 0` and deceleration-of-growth parameter `0 ≤ p ≤ 1`. Chowell estimates them by
weighted nonlinear least squares: `Θ̂` minimizes `∑ᵢ w_{tᵢ} (f(tᵢ, Θ) - y_{tᵢ}) ^ 2`, where
`f(tᵢ, Θ)` is the model solution at the observation time `tᵢ` and `y_{tᵢ}` the observed data,
with the ordinary weights `w_{tᵢ} = 1`, the weights `w_{tᵢ} = 1 / y_{tᵢ}`, which give more
weight to smaller data points, or the exponential-smoothing weights
`w_{t_{n-i}} = α (1 - α) ^ (i - 1)`, `i = 0, …, n - 1`, `0 < α < 1`, which give more weight to
recent data points.

Observations are indexed by `Fin n`, the index `i` standing for the source's `t_{i+1}`.

## Main definitions

* `admissibleParameters`: the parameters `(r, p)` with `r > 0` and `0 ≤ p ≤ 1`.
* `weightedSSE`: the weighted sum of squared residuals.
* `IsLeastSquaresEstimate`: `Θ̂` is admissible and minimizes `weightedSSE` over the admissible
  parameters.
* `ordinaryWeights`, `inverseDataWeights`, `smoothingWeights`: the three weightings.

## Main results

* `weightedSSE_nonneg`, `weightedSSE_ordinaryWeights`: the objective is nonnegative for
  nonnegative weights, and is the ordinary sum of squared residuals for the ordinary weights.
* `inverseDataWeights_lt`: smaller positive data points get larger weights.
* `smoothingWeights_pos`, `smoothingWeights_eq_mul`, `smoothingWeights_lt`: for `0 < α < 1` the
  exponential-smoothing weights are positive and larger for more recent observations, and
  consecutive weights differ by the factor `1 - α`.

## References

* G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A primer
  for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling 2(3)
  (2017), 379–398, Section 2.1.1, Eq. (1), and Sections 5 and 5.1,
  <https://doi.org/10.1016/j.idm.2017.08.001>.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.GeneralizedGrowthFit

/-- **Admissible parameters of the generalized-growth model**: `Θ = (r, p)` with growth rate
`r > 0` and deceleration-of-growth parameter `p ∈ [0, 1]`.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 2.1.1, Eq. (1), https://doi.org/10.1016/j.idm.2017.08.001. -/
def admissibleParameters : Set (ℝ × ℝ) :=
  Set.Ioi 0 ×ˢ Set.Icc 0 1

/-- **Weighted sum of squared residuals** `∑ᵢ wᵢ (f(tᵢ, Θ) - yᵢ) ^ 2` of `f`, evaluated at the
parameters `Θ`, against the data `y` observed at the times `t`, with weights `w`. In the source
`f(tᵢ, Θ)` is the model solution at `tᵢ` (for the generalized-growth model, the cumulative cases or
the incidence with `C(0)` fixed) and the weights are nonnegative; the definition accepts any
function `f` and any weights.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 5.1 (the weighted objective function),
https://doi.org/10.1016/j.idm.2017.08.001. -/
def weightedSSE {n : ℕ} (f : ℝ → ℝ × ℝ → ℝ) (t y w : Fin n → ℝ) (Θ : ℝ × ℝ) : ℝ :=
  ∑ i, w i * (f (t i) Θ - y i) ^ 2

/-- **Weighted nonlinear least-squares estimate** of the generalized-growth parameters:
`Θhat` is admissible and minimizes `weightedSSE f t y w` over the admissible parameters, the
source's `Θ̂ = argmin_Θ ∑ᵢ w_{tᵢ} (f(tᵢ, Θ) - y_{tᵢ}) ^ 2` with `Θ = (r, p)`, where `f` is the
model solution.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Sections 5 and 5.1, https://doi.org/10.1016/j.idm.2017.08.001. -/
def IsLeastSquaresEstimate {n : ℕ} (f : ℝ → ℝ × ℝ → ℝ) (t y w : Fin n → ℝ) (Θhat : ℝ × ℝ) :
    Prop :=
  Θhat ∈ admissibleParameters ∧ IsMinOn (weightedSSE f t y w) admissibleParameters Θhat

/-- **Ordinary least-squares weights** `wᵢ = 1`, the equal-weight case.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 5 (the unweighted objective) and Section 5.1 ("When each data point
should not be given equal weight"), https://doi.org/10.1016/j.idm.2017.08.001. -/
def ordinaryWeights (n : ℕ) : Fin n → ℝ :=
  fun _ => 1

/-- **Inverse-data weights** `wᵢ = 1 / yᵢ`, which give more weight to smaller data points when
the data are positive. The source's formula is undefined at a zero data point, where Lean's
`1 / 0 = 0` gives the weight `0`.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 5.1, https://doi.org/10.1016/j.idm.2017.08.001. -/
noncomputable def inverseDataWeights {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => 1 / y i

/-- **Exponential-smoothing weights** `w_{t_{n-k}} = α (1 - α) ^ (k - 1)` for
`k = 0, 1, …, n - 1`, the source's formula: in the indexing by `Fin n`, the observation `i`
(the source's `t_{i+1}`, so `k = n - 1 - i`) gets `α (1 - α) ^ (n - 2 - i)`, an integer power.
The most recent observation gets `α / (1 - α)` and the one before it `α`; the source takes
`0 < α < 1`, and the weights decrease exponentially from recent to older observations.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 5.1, https://doi.org/10.1016/j.idm.2017.08.001. -/
noncomputable def smoothingWeights (n : ℕ) (α : ℝ) : Fin n → ℝ :=
  fun i => α * (1 - α) ^ ((n : ℤ) - 2 - i)

/-- **The weighted objective is nonnegative** when the weights are.

Source: derived here, for the weighted objective function of G. Chowell, "Fitting dynamic models
to epidemic outbreaks with quantified uncertainty: A primer for parameter uncertainty,
identifiability, and forecasts", Infectious Disease Modelling 2(3) (2017), 379–398, Section 5.1,
https://doi.org/10.1016/j.idm.2017.08.001. -/
theorem weightedSSE_nonneg {n : ℕ} (f : ℝ → ℝ × ℝ → ℝ) (t y : Fin n → ℝ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (Θ : ℝ × ℝ) : 0 ≤ weightedSSE f t y w Θ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- **With the ordinary weights `wᵢ = 1` the objective is the sum of squared residuals**
`∑ᵢ (f(tᵢ, Θ) - yᵢ) ^ 2` of ordinary least squares.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 5 (the unweighted objective) and Section 5.1 (its weighted form),
https://doi.org/10.1016/j.idm.2017.08.001. -/
theorem weightedSSE_ordinaryWeights {n : ℕ} (f : ℝ → ℝ × ℝ → ℝ) (t y : Fin n → ℝ)
    (Θ : ℝ × ℝ) : weightedSSE f t y (ordinaryWeights n) Θ = ∑ i, (f (t i) Θ - y i) ^ 2 := by
  simp [weightedSSE, ordinaryWeights]

/-- **Smaller data points get larger inverse-data weights** `wᵢ = 1 / yᵢ`: if `0 < yᵢ < yⱼ`, then
`1 / yⱼ < 1 / yᵢ`.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 5.1 ("If we want to give more weight to smaller data points"),
https://doi.org/10.1016/j.idm.2017.08.001. -/
theorem inverseDataWeights_lt {n : ℕ} {y : Fin n → ℝ} {i j : Fin n} (hi : 0 < y i)
    (hij : y i < y j) : inverseDataWeights y j < inverseDataWeights y i :=
  one_div_lt_one_div_of_lt hi hij

/-- **The exponential-smoothing weights `wᵢ = α (1 - α) ^ (n - 2 - i)` are positive** for
`0 < α < 1`.

Source: derived here, for the weights of G. Chowell, "Fitting dynamic models to epidemic
outbreaks with quantified uncertainty: A primer for parameter uncertainty, identifiability, and
forecasts", Infectious Disease Modelling 2(3) (2017), 379–398, Section 5.1,
https://doi.org/10.1016/j.idm.2017.08.001. -/
theorem smoothingWeights_pos {n : ℕ} {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) (i : Fin n) :
    0 < smoothingWeights n α i :=
  mul_pos h₀ (zpow_pos (by linarith) _)

/-- **Consecutive exponential-smoothing weights differ by the factor `1 - α`**: for
observations `i` and `j = i + 1` (the source's `t_{i+1}` and `t_{i+2}`),
`wᵢ = (1 - α) wⱼ`, for every `α ≠ 1`, where `wᵢ = α (1 - α) ^ (n - 2 - i)`.

Source: derived here from the weights of G. Chowell, "Fitting dynamic models to epidemic
outbreaks with quantified uncertainty: A primer for parameter uncertainty, identifiability,
and forecasts", Infectious Disease Modelling 2(3) (2017), 379–398, Section 5.1, which takes
`0 < α < 1` and says that "the weights assigned to observations decrease exponentially as we
move from recent to older data", https://doi.org/10.1016/j.idm.2017.08.001. -/
theorem smoothingWeights_eq_mul {n : ℕ} {α : ℝ} (h₁ : α ≠ 1) {i j : Fin n}
    (hij : j.val = i.val + 1) :
    smoothingWeights n α i = (1 - α) * smoothingWeights n α j := by
  have hb : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  have he : (n : ℤ) - 2 - (i : ℤ) = 1 + ((n : ℤ) - 2 - (j : ℤ)) := by
    have : (j : ℤ) = (i : ℤ) + 1 := by exact_mod_cast hij
    omega
  simp only [smoothingWeights]
  rw [he, zpow_add₀ hb, zpow_one]
  ring

/-- **More recent observations get larger exponential-smoothing weights**
`wᵢ = α (1 - α) ^ (n - 2 - i)`: for `0 < α < 1` and observations `i < j` (so `j` is the more
recent), `wᵢ < wⱼ`.

Source: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A
primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling
2(3) (2017), 379–398, Section 5.1 ("simple exponential smoothing can be used to assign higher
weights to more recent data points relative to older data points"),
https://doi.org/10.1016/j.idm.2017.08.001. -/
theorem smoothingWeights_lt {n : ℕ} {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) {i j : Fin n}
    (hij : i < j) : smoothingWeights n α i < smoothingWeights n α j := by
  have hlt : (n : ℤ) - 2 - (j : ℤ) < (n : ℤ) - 2 - (i : ℤ) := by
    have : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    omega
  exact mul_lt_mul_of_pos_left
    (zpow_lt_zpow_right_of_lt_one₀ (by linarith) (by linarith) hlt) h₀

end Domains.Biology.Epidemiology.GeneralizedGrowthFit
