/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.DiscreteDelay

/-!
# Replicator dynamics with strategy-dependent time delays

A symmetric two-player game has strategies `C` and `D` and payoffs `a, b` to `C` against `C, D`
and `c, d` to `D` against `C, D`. In a population of `p_C` `C`-players and `p_D` `D`-players,
with `p = p_C + p_D` and frequency `x = p_C / p`, the average payoffs are
`U_C(x) = a x + b (1 - x)` and `U_D(x) = c x + d (1 - x)` (`payoff`). Individuals die at rate `1`
and the offspring of a `C`- (resp. `D`-) player appear `τ_C ≥ 0` (resp. `τ_D ≥ 0`) time units
after the game that produced them:

  `p_i'(t) = -p_i(t) + p_i(t - τ_i) U_i(t - τ_i)`,  `i = C, D`.

The frequency and the population size then solve the system (`IsSolution`)

  `x'(t) = (x(t - τ_C) p(t - τ_C) U_C(t - τ_C) (1 - x(t))`
  `          - (1 - x(t - τ_D)) p(t - τ_D) U_D(t - τ_D) x(t)) / p(t)`,
  `p'(t) = -p(t) + x(t - τ_C) p(t - τ_C) U_C(t - τ_C) + (1 - x(t - τ_D)) p(t - τ_D) U_D(t - τ_D)`,

with history `x = φ_x`, `p = φ_p` on `[-τ_M, 0]`, `τ_M = max τ_C τ_D`.

## Main definitions

* `IsSolution`: solutions `(x, p)` of the system with a given history.
* `stationaryFunction`: the stationary-state function `F` of equation (13) of the source.
* `growthRate`: the growth rate `λ(x) = (τ_C - τ_D)⁻¹ log (U_C(x) / U_D(x))`.
* `IsStationaryFrequency`: the frequencies that some solution keeps for all `t ≥ 0`.

## Main results

* `isSolution_of_population`: for `τ_C ≥ 0`, populations `p_C`, `p_D` continuous on `[-τ_M, ∞)`,
  with `p_C + p_D ≠ 0` there and right derivatives `p_i' = -p_i + p_i(t - τ_i) U_i(t - τ_i)` at
  every `t ≥ 0`, give a solution `(p_C / p, p)`.
* `wellPosed`: for nonnegative payoffs and delays and a continuous history with `0 ≤ φ_x ≤ 1`,
  `φ_p ≥ 0` and `φ_p(0) > 0`, there is a solution, it has `0 ≤ x ≤ 1` and `p > 0` for `t ≥ 0`, and
  every solution with that history agrees with it on `[-τ_M, ∞)`.
* `isSolution_stationary`: for `τ_C ≠ τ_D`, if `F(x̄) = 0` and `U_C(x̄), U_D(x̄) > 0`, then
  `x ≡ x̄`, `p(t) = p₀ e^{λ(x̄) t}` is a solution for every `p₀ ≠ 0`, with the same formulas as
  history.
* `IsSolution.stationary`, `isStationaryFrequency_iff`: for `τ_C, τ_D ≥ 0`, `τ_C ≠ τ_D` and
  `x̄ ∈ (0, 1)` with `U_C(x̄), U_D(x̄) > 0`, `x̄` is a stationary frequency iff `F(x̄) = 0`, and the
  population of every solution with frequency `x̄` lies between two multiples of `e^{λ(x̄) t}`, so
  it grows exponentially when `λ(x̄) > 0` and dies out when `λ(x̄) < 0`.
* `isStationaryFrequency_iff_isRestPoint`: for equal delays `τ_C = τ_D ≥ 0`, a frequency
  `x̄ ∈ (0, 1)` with `U_C(x̄) ≥ 0` is stationary iff `(x̄, 1 - x̄)` is a rest point of the
  replicator dynamics of the game, that is, when `b - d + c - a ≠ 0`, iff
  `x̄ = (b - d) / (b - d + c - a)`.
* `stationaryFunction_examples`: for one game with unequal delays, a zero of `F` stops being one
  when the delays change and when a constant is added to a column of the payoff matrix, which
  moves no interior rest point of the replicator dynamics.
* `stagHunt_stationaryFrequency`, `stagHunt_one_lt_of_growthRate_pos`: for the stag hunt
  `!![a, 0; β a, β a]` with `a, β > 0` and delays `τ_C ≥ 0`, `τ_D > 0`, `τ_C ≠ τ_D`, the only
  positive zero of `F` is
  `(τ_D a β^{τ_C / (τ_C - τ_D)} / W_p(τ_D β a e^{τ_D}))^{(τ_C - τ_D) / τ_D}`, with `W_p` the
  principal branch `lambertW` of the Lambert function; for `0 < β ≤ 1`, `τ_D ≥ 0` and
  `τ_C ≠ τ_D`, a positive growth rate at a positive zero of `F` needs `a β > 1`, so `a > 1`.

## Implementation notes

The populations `(p_C, p_D) = (x p, (1 - x) p)` solve a delay differential equation whose
right-hand side, extended from the nonnegative quadrant by positive parts, is globally Lipschitz
for any payoffs; `MathlibExt.Analysis.ODE.DiscreteDelay` gives its well-posedness by the method of
steps. For nonnegative payoffs and delays and a history with `0 ≤ φ_x ≤ 1` and `φ_p ≥ 0`, every
solution keeps `0 ≤ x ≤ 1` and `p > 0` for `t ≥ 0`, step by step, so it is a solution of that
equation. For delays `τ_C, τ_D ≥ 0` with `τ_C ≠ τ_D` and a stationary frequency `x̄ ∈ (0, 1)`
with `U_C(x̄), U_D(x̄) > 0`, the frequency equation forces `p(t - τ_C) U_C(x̄) = p(t - τ_D) U_D(x̄)`
for `t ≥ τ_M`, so `e^{-λ t} p(t)`, with `λ = λ(x̄)`, is periodic on `[0, ∞)` with period
`|τ_C - τ_D|`, and averaging the population equation over a period gives `F(x̄) = 0`
(`MathlibExt.Analysis.ODE.DiscreteDelay.add_one_eq_mul_exp_of_add_period`).

## References

* J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*,
  arXiv:2102.03823 (2021), Section II (equations (1)–(13), Propositions 1 and 2), Section III.A
  (equations (14)–(17)) and Appendix, Section 1.
-/

@[expose] public section

open Set Filter Function
open scoped Topology NNReal Matrix

open MathlibExt.Biology.Dynamics
open MetaMathlibExt (lambertW lambertW_mul_exp)

namespace Domains.Biology.Dynamics.StrategyDependentDelays

open MathlibExt.Analysis.ODE.DiscreteDelay

/- The average payoff `u x + v (1 - x)` of a strategy that earns `u` against `C` and `v` against
`D` when `C` has frequency `x`: `payoff a b x` is `U_C(x)` and `payoff c d x` is `U_D(x)`
(J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), equation (1)). -/
def payoff (u v x : ℝ) : ℝ := u * x + v * (1 - x)

/-- **Solution of the replicator dynamics with strategy-dependent time delays.** For payoffs
`a, b, c, d`, delays `τ_C, τ_D` and a history `(φ_x, φ_p)`, with `τ_M = max τ_C τ_D`,
`IsSolution a b c d τC τD φx φp x p` says that the frequency `x` of `C` and the population size
`p` satisfy: `x = φ_x` and `p = φ_p` on `[-τ_M, 0]`; `x` and `p` are continuous on `[-τ_M, ∞)`;
`p(t) ≠ 0` for `t ≥ 0`; and at every `t ≥ 0` the right derivatives are
`x'(t) = (x(t - τ_C) p(t - τ_C) U_C(x(t - τ_C)) (1 - x(t))`
`  - (1 - x(t - τ_D)) p(t - τ_D) U_D(x(t - τ_D)) x(t)) / p(t)` and
`p'(t) = -p(t) + x(t - τ_C) p(t - τ_C) U_C(x(t - τ_C))`
`  + (1 - x(t - τ_D)) p(t - τ_D) U_D(x(t - τ_D))`,
with `U_C(y) = a y + b (1 - y)` and `U_D(y) = c y + d (1 - y)`. No sign is imposed on the
history; the intended delays are `τ_C, τ_D ≥ 0`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.A, equations (5), (7) and
(8). -/
structure IsSolution (a b c d τC τD : ℝ) (φx φp x p : ℝ → ℝ) : Prop where
  /-- The frequency equals its history on `[-τ_M, 0]`. -/
  eqOn_freq : EqOn x φx (Icc (-max τC τD) 0)
  /-- The population size equals its history on `[-τ_M, 0]`. -/
  eqOn_size : EqOn p φp (Icc (-max τC τD) 0)
  /-- The frequency is continuous on `[-τ_M, ∞)`. -/
  continuousOn_freq : ContinuousOn x (Ici (-max τC τD))
  /-- The population size is continuous on `[-τ_M, ∞)`. -/
  continuousOn_size : ContinuousOn p (Ici (-max τC τD))
  /-- The population size does not vanish for `t ≥ 0`. -/
  size_ne_zero : ∀ t, 0 ≤ t → p t ≠ 0
  /-- The frequency equation. -/
  hasDerivWithinAt_freq : ∀ t, 0 ≤ t → HasDerivWithinAt x
    ((x (t - τC) * p (t - τC) * payoff a b (x (t - τC)) * (1 - x t) -
      (1 - x (t - τD)) * p (t - τD) * payoff c d (x (t - τD)) * x t) / p t) (Ici t) t
  /-- The population equation. -/
  hasDerivWithinAt_size : ∀ t, 0 ≤ t → HasDerivWithinAt p
    (-p t + x (t - τC) * p (t - τC) * payoff a b (x (t - τC)) +
      (1 - x (t - τD)) * p (t - τD) * payoff c d (x (t - τD))) (Ici t) t

theorem payoff_nonneg {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x ∈ Icc 0 1) :
    0 ≤ payoff u v x := by
  unfold payoff
  have := hx.1; have := hx.2
  positivity

/-! ### The population equation -/

-- `u v / (u + v)`, with `0 / 0 = 0`.
private noncomputable def hm (u v : ℝ) : ℝ := u * v / (u + v)

private theorem hm_comm (u v : ℝ) : hm u v = hm v u := by
  simp only [hm, mul_comm u v, add_comm u v]

private theorem abs_hm_sub_hm_le {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv : 0 ≤ v) :
    |hm u₁ v - hm u₂ v| ≤ |u₁ - u₂| := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [hm]
  have h1 : 0 < u₁ + v := by linarith
  have h2 : 0 < u₂ + v := by linarith
  have key : hm u₁ v - hm u₂ v = v ^ 2 * (u₁ - u₂) / ((u₁ + v) * (u₂ + v)) := by
    simp only [hm]
    field_simp
    ring
  rw [key, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2), abs_of_nonneg (sq_nonneg v),
    div_le_iff₀ (mul_pos h1 h2)]
  have : v ^ 2 ≤ (u₁ + v) * (u₂ + v) := by nlinarith
  nlinarith [abs_nonneg (u₁ - u₂)]

private theorem abs_hm_sub_hm_le' {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) : |hm u₁ v₁ - hm u₂ v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  have h1 := abs_hm_sub_hm_le hu₁ hu₂ hv₁
  have h2 := abs_hm_sub_hm_le hv₁ hv₂ hu₂
  rw [hm_comm v₁, hm_comm v₂] at h2
  calc |hm u₁ v₁ - hm u₂ v₂| = |(hm u₁ v₁ - hm u₂ v₁) + (hm u₂ v₁ - hm u₂ v₂)| := by ring_nf
    _ ≤ |hm u₁ v₁ - hm u₂ v₁| + |hm u₂ v₁ - hm u₂ v₂| := abs_add_le _ _
    _ ≤ |u₁ - u₂| + |v₁ - v₂| := add_le_add h1 h2

/- Birth rate `u (a u + b v) / (u + v)` of `C`-offspring from `u` `C`-players and `v` `D`-players,
written as `a u - (a - b) u v / (u + v)` and evaluated at the positive parts, and the birth rate
`v (c u + d v) / (u + v)` of `D`-offspring. -/
private noncomputable def birthC (a b : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  a * max (z 0) 0 - (a - b) * hm (max (z 0) 0) (max (z 1) 0)

private noncomputable def birthD (c d : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  d * max (z 1) 0 - (d - c) * hm (max (z 0) 0) (max (z 1) 0)

private theorem hm_mul (x p : ℝ) : hm (x * p) ((1 - x) * p) = x * (1 - x) * p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [hm]
  simp only [hm]
  rw [show x * p + (1 - x) * p = p by ring]
  field_simp

private theorem birthC_eq {a b x p : ℝ} (hx : x ∈ Icc 0 1) (hp : 0 ≤ p) :
    birthC a b ![x * p, (1 - x) * p] = x * p * payoff a b x := by
  have h1 : max (x * p) 0 = x * p := max_eq_left (mul_nonneg hx.1 hp)
  have h2 : max ((1 - x) * p) 0 = (1 - x) * p := max_eq_left (mul_nonneg (by linarith [hx.2]) hp)
  simp only [birthC, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, hm_mul, payoff]
  ring

private theorem birthD_eq {c d x p : ℝ} (hx : x ∈ Icc 0 1) (hp : 0 ≤ p) :
    birthD c d ![x * p, (1 - x) * p] = (1 - x) * p * payoff c d x := by
  have h1 : max (x * p) 0 = x * p := max_eq_left (mul_nonneg hx.1 hp)
  have h2 : max ((1 - x) * p) 0 = (1 - x) * p := max_eq_left (mul_nonneg (by linarith [hx.2]) hp)
  simp only [birthD, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, hm_mul, payoff]
  ring

-- With `u, v ≥ 0`, `a u - (a - b) u v / (u + v) = u (a u + b v) / (u + v)`.
private theorem sub_hm_eq {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * u - (a - b) * hm u v = u * (a * u + b * v) / (u + v) := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hm, hu0, hv0]
  simp only [hm]
  field_simp
  ring

private theorem birthC_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : Fin 2 → ℝ) :
    0 ≤ birthC a b z := by
  have hu : 0 ≤ max (z 0) 0 := le_max_right _ _
  have hv : 0 ≤ max (z 1) 0 := le_max_right _ _
  rw [birthC, sub_hm_eq hu hv]
  positivity

private theorem birthD_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (z : Fin 2 → ℝ) :
    0 ≤ birthD c d z := by
  have hu : 0 ≤ max (z 0) 0 := le_max_right _ _
  have hv : 0 ≤ max (z 1) 0 := le_max_right _ _
  rw [birthD, hm_comm, sub_hm_eq hv hu]
  positivity

private theorem abs_max_sub_max_le_dist (z₁ z₂ : Fin 2 → ℝ) (i : Fin 2) :
    |max (z₁ i) 0 - max (z₂ i) 0| ≤ dist z₁ z₂ :=
  (abs_max_sub_max_le_abs _ _ _).trans ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist _ _ i))

private theorem abs_birthC_sub_le (a b : ℝ) (z₁ z₂ : Fin 2 → ℝ) :
    |birthC a b z₁ - birthC a b z₂| ≤ (|a| + 2 * |a - b|) * dist z₁ z₂ := by
  have h0 := abs_max_sub_max_le_dist z₁ z₂ 0
  have h1 := abs_max_sub_max_le_dist z₁ z₂ 1
  have hh := abs_hm_sub_hm_le' (le_max_right (z₁ 0) 0) (le_max_right (z₁ 1) 0)
    (le_max_right (z₂ 0) 0) (le_max_right (z₂ 1) 0)
  have key : birthC a b z₁ - birthC a b z₂ = a * (max (z₁ 0) 0 - max (z₂ 0) 0) -
      (a - b) * (hm (max (z₁ 0) 0) (max (z₁ 1) 0) - hm (max (z₂ 0) 0) (max (z₂ 1) 0)) := by
    simp only [birthC]; ring
  rw [key]
  calc _ ≤ |a * (max (z₁ 0) 0 - max (z₂ 0) 0)| +
        |(a - b) * (hm (max (z₁ 0) 0) (max (z₁ 1) 0) - hm (max (z₂ 0) 0) (max (z₂ 1) 0))| :=
        abs_sub _ _
    _ = |a| * |max (z₁ 0) 0 - max (z₂ 0) 0| +
        |a - b| * |hm (max (z₁ 0) 0) (max (z₁ 1) 0) - hm (max (z₂ 0) 0) (max (z₂ 1) 0)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |a| * dist z₁ z₂ + |a - b| * (dist z₁ z₂ + dist z₁ z₂) := by
        gcongr
        exact hh.trans (add_le_add h0 h1)
    _ = (|a| + 2 * |a - b|) * dist z₁ z₂ := by ring

private theorem abs_birthD_sub_le (c d : ℝ) (z₁ z₂ : Fin 2 → ℝ) :
    |birthD c d z₁ - birthD c d z₂| ≤ (|d| + 2 * |d - c|) * dist z₁ z₂ := by
  have h0 := abs_max_sub_max_le_dist z₁ z₂ 0
  have h1 := abs_max_sub_max_le_dist z₁ z₂ 1
  have hh := abs_hm_sub_hm_le' (le_max_right (z₁ 0) 0) (le_max_right (z₁ 1) 0)
    (le_max_right (z₂ 0) 0) (le_max_right (z₂ 1) 0)
  have key : birthD c d z₁ - birthD c d z₂ = d * (max (z₁ 1) 0 - max (z₂ 1) 0) -
      (d - c) * (hm (max (z₁ 0) 0) (max (z₁ 1) 0) - hm (max (z₂ 0) 0) (max (z₂ 1) 0)) := by
    simp only [birthD]; ring
  rw [key]
  calc _ ≤ |d * (max (z₁ 1) 0 - max (z₂ 1) 0)| +
        |(d - c) * (hm (max (z₁ 0) 0) (max (z₁ 1) 0) - hm (max (z₂ 0) 0) (max (z₂ 1) 0))| :=
        abs_sub _ _
    _ = |d| * |max (z₁ 1) 0 - max (z₂ 1) 0| +
        |d - c| * |hm (max (z₁ 0) 0) (max (z₁ 1) 0) - hm (max (z₂ 0) 0) (max (z₂ 1) 0)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |d| * dist z₁ z₂ + |d - c| * (dist z₁ z₂ + dist z₁ z₂) := by
        gcongr
        exact hh.trans (add_le_add h0 h1)
    _ = (|d| + 2 * |d - c|) * dist z₁ z₂ := by ring

/- The right-hand side of the population equation for `(p_C, p_D)`, with delayed states `w 0`
(delay `τ_C`) and `w 1` (delay `τ_D`). -/
private noncomputable def popField (a b c d : ℝ) (_t : ℝ) (z : Fin 2 → ℝ)
    (w : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-z 0 + birthC a b (w 0), -z 1 + birthD c d (w 1)]

private noncomputable def popLip (a b c d : ℝ) : ℝ≥0 :=
  ⟨1 + (|a| + 2 * |a - b|) + (|d| + 2 * |d - c|), by positivity⟩

private theorem lipschitzWith_popField (a b c d t : ℝ) :
    LipschitzWith (popLip a b c d) fun q : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) =>
      popField a b c d t q.1 q.2 := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_
  have hd12 : dist q₁ q₂ = max (dist q₁.1 q₂.1) (dist q₁.2 q₂.2) := Prod.dist_eq
  have hz : ∀ i, |q₁.1 i - q₂.1 i| ≤ dist q₁ q₂ := fun i => by
    rw [hd12, ← Real.dist_eq]
    exact (dist_le_pi_dist q₁.1 q₂.1 i).trans (le_max_left _ _)
  have hw : ∀ i, dist (q₁.2 i) (q₂.2 i) ≤ dist q₁ q₂ := fun i => by
    rw [hd12]
    exact (dist_le_pi_dist q₁.2 q₂.2 i).trans (le_max_right _ _)
  have hD : 0 ≤ dist q₁ q₂ := dist_nonneg
  have hA : 0 ≤ |a| + 2 * |a - b| := by positivity
  have hB : 0 ≤ |d| + 2 * |d - c| := by positivity
  have hK : ((popLip a b c d : ℝ≥0) : ℝ) = 1 + (|a| + 2 * |a - b|) + (|d| + 2 * |d - c|) := rfl
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq, hK]
  fin_cases i
  · simp only [popField, Fin.zero_eta, Matrix.cons_val_zero]
    have h1 := abs_birthC_sub_le a b (q₁.2 0) (q₂.2 0)
    calc |-q₁.1 0 + birthC a b (q₁.2 0) - (-q₂.1 0 + birthC a b (q₂.2 0))|
        ≤ |q₁.1 0 - q₂.1 0| + |birthC a b (q₁.2 0) - birthC a b (q₂.2 0)| := by
          rw [show -q₁.1 0 + birthC a b (q₁.2 0) - (-q₂.1 0 + birthC a b (q₂.2 0)) =
            -(q₁.1 0 - q₂.1 0) + (birthC a b (q₁.2 0) - birthC a b (q₂.2 0)) by ring]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ dist q₁ q₂ + (|a| + 2 * |a - b|) * dist q₁ q₂ :=
          add_le_add (hz 0) (h1.trans (mul_le_mul_of_nonneg_left (hw 0) hA))
      _ ≤ _ := by nlinarith
  · simp only [popField, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := abs_birthD_sub_le c d (q₁.2 1) (q₂.2 1)
    calc |-q₁.1 1 + birthD c d (q₁.2 1) - (-q₂.1 1 + birthD c d (q₂.2 1))|
        ≤ |q₁.1 1 - q₂.1 1| + |birthD c d (q₁.2 1) - birthD c d (q₂.2 1)| := by
          rw [show -q₁.1 1 + birthD c d (q₁.2 1) - (-q₂.1 1 + birthD c d (q₂.2 1)) =
            -(q₁.1 1 - q₂.1 1) + (birthD c d (q₁.2 1) - birthD c d (q₂.2 1)) by ring]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ dist q₁ q₂ + (|d| + 2 * |d - c|) * dist q₁ q₂ :=
          add_le_add (hz 1) (h1.trans (mul_le_mul_of_nonneg_left (hw 1) hB))
      _ ≤ _ := by nlinarith

private theorem continuous_popField (a b c d : ℝ) :
    Continuous fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) =>
      popField a b c d q.1 q.2.1 q.2.2 :=
  (lipschitzWith_popField a b c d 0).continuous.comp continuous_snd

/-! ### Every solution keeps `0 ≤ x ≤ 1` and `p > 0` -/

section Solution

variable {a b c d τC τD : ℝ} {φx φp x p : ℝ → ℝ}

theorem IsSolution.size_pos (h : IsSolution a b c d τC τD φx φp x p) (hτC : 0 ≤ τC)
    (hφp : 0 ≤ φp 0) {t : ℝ} (ht : 0 ≤ t) : 0 < p t := by
  have hM : 0 ≤ max τC τD := le_max_of_le_left hτC
  have h0mem : (0 : ℝ) ∈ Icc (-max τC τD) 0 := ⟨by linarith, le_rfl⟩
  have hp0 : 0 < p 0 := lt_of_le_of_ne (h.eqOn_size h0mem ▸ hφp) (h.size_ne_zero 0 le_rfl).symm
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn p (Icc 0 t) := h.continuousOn_size.mono fun s hs => by
    simp only [mem_Ici]; linarith [hs.1]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcont ⟨hneg, hp0.le⟩
  exact h.size_ne_zero s hs.1 hs0

/- The populations `p_C = x p` and `p_D = (1 - x) p` of a solution solve
`p_C' = -p_C + p_C(t - τ_C) U_C(t - τ_C)` and `p_D' = -p_D + p_D(t - τ_D) U_D(t - τ_D)`. -/
theorem IsSolution.hasDerivWithinAt_popC (h : IsSolution a b c d τC τD φx φp x p) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s => x s * p s)
      (-(x t * p t) + x (t - τC) * p (t - τC) * payoff a b (x (t - τC))) (Ici t) t := by
  have hp := h.size_ne_zero t ht
  convert (h.hasDerivWithinAt_freq t ht).mul (h.hasDerivWithinAt_size t ht) using 1
  field_simp
  ring

theorem IsSolution.hasDerivWithinAt_popD (h : IsSolution a b c d τC τD φx φp x p) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s => (1 - x s) * p s)
      (-((1 - x t) * p t) + (1 - x (t - τD)) * p (t - τD) * payoff c d (x (t - τD))) (Ici t)
      t := by
  have hp := h.size_ne_zero t ht
  convert ((h.hasDerivWithinAt_freq t ht).const_sub 1).mul (h.hasDerivWithinAt_size t ht)
    using 1
  field_simp
  ring

/-- **Frequency form of the population equations with strategy-dependent delays.** Let `τ_C ≥ 0`,
let `p_C` and `p_D` be continuous on `[-τ_M, ∞)` with `p = p_C + p_D ≠ 0` there, and let them
have, at every `t ≥ 0`, right derivatives `p_C'(t) = -p_C(t) + p_C(t - τ_C) U_C(x(t - τ_C))` and
`p_D'(t) = -p_D(t) + p_D(t - τ_D) U_D(x(t - τ_D))`, where `x = p_C / p`,
`U_C(y) = a y + b (1 - y)` and `U_D(y) = c y + d (1 - y)`. Then the frequency `x = p_C / p` and
the size `p` solve the system, with history `(x, p)` on `[-τ_M, 0]`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.A, equations (4)–(7). -/
theorem isSolution_of_population {pC pD : ℝ → ℝ} (hCc : ContinuousOn pC (Ici (-max τC τD)))
    (hDc : ContinuousOn pD (Ici (-max τC τD))) (hp : ∀ s, -max τC τD ≤ s → pC s + pD s ≠ 0)
    (hτC : 0 ≤ τC)
    (hdC : ∀ t, 0 ≤ t → HasDerivWithinAt pC (-pC t + pC (t - τC) *
      payoff a b (pC (t - τC) / (pC (t - τC) + pD (t - τC)))) (Ici t) t)
    (hdD : ∀ t, 0 ≤ t → HasDerivWithinAt pD (-pD t + pD (t - τD) *
      payoff c d (pC (t - τD) / (pC (t - τD) + pD (t - τD)))) (Ici t) t) :
    IsSolution a b c d τC τD (fun s => pC s / (pC s + pD s)) (fun s => pC s + pD s)
      (fun s => pC s / (pC s + pD s)) (fun s => pC s + pD s) := by
  have hM : 0 ≤ max τC τD := le_max_of_le_left hτC
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, hCc.div (hCc.add hDc) fun s hs => hp s hs,
    hCc.add hDc, fun t ht => hp t (by linarith), fun t ht => ?_, fun t ht => ?_⟩
  · have h0 := hp t (by linarith)
    have h1 := hp (t - τC) (by linarith [le_max_left τC τD])
    have h2 := hp (t - τD) (by linarith [le_max_right τC τD])
    refine ((hdC t ht).div ((hdC t ht).add (hdD t ht)) h0).congr_deriv ?_
    simp only [Pi.add_apply]
    set UC := payoff a b (pC (t - τC) / (pC (t - τC) + pD (t - τC)))
    set UD := payoff c d (pC (t - τD) / (pC (t - τD) + pD (t - τD)))
    field_simp
    ring
  · have h1 := hp (t - τC) (by linarith [le_max_left τC τD])
    have h2 := hp (t - τD) (by linarith [le_max_right τC τD])
    refine ((hdC t ht).add (hdD t ht)).congr_deriv ?_
    set UC := payoff a b (pC (t - τC) / (pC (t - τC) + pD (t - τC)))
    set UD := payoff c d (pC (t - τD) / (pC (t - τD) + pD (t - τD)))
    field_simp
    ring

/- Solutions stay in the simplex: for nonnegative payoffs and delays and a history with
`0 ≤ φ_x ≤ 1` and `φ_p ≥ 0` on `[-τ_M, 0]`, every solution has `0 ≤ x(t) ≤ 1` and `p(t) > 0` for
all `t ≥ 0`. -/
theorem IsSolution.mem_Icc_and_pos (h : IsSolution a b c d τC τD φx φp x p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD)
    (hφx : ∀ s ∈ Icc (-max τC τD) 0, φx s ∈ Icc 0 1)
    (hφp : ∀ s ∈ Icc (-max τC τD) 0, 0 ≤ φp s) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Icc 0 1 ∧ 0 < p t := by
  set r := max τC τD with hr
  have hr0 : 0 ≤ r := le_max_of_le_left hτC
  have hφp0 : 0 ≤ φp 0 := hφp 0 ⟨by linarith, le_rfl⟩
  have hpos : ∀ s, 0 ≤ s → 0 < p s := fun s hs => h.size_pos hτC hφp0 hs
  obtain ⟨k, hk, hkτ⟩ := exists_step (![τC, τD] : Fin 2 → ℝ)
  have hkC : τC ≤ 0 ∨ k ≤ τC := by simpa using hkτ 0
  have hkD : τD ≤ 0 ∨ k ≤ τD := by simpa using hkτ 1
  -- Continuity of `x` and of the populations on `[0, ∞)`.
  have hxc : ContinuousOn x (Ici 0) := h.continuousOn_freq.mono fun s hs => by
    simp only [mem_Ici] at hs ⊢; linarith
  have hpc : ContinuousOn p (Ici 0) := h.continuousOn_size.mono fun s hs => by
    simp only [mem_Ici] at hs ⊢; linarith
  -- A coefficient `-1 + U(x(max s 0))`, continuous on the whole line.
  have hcoef : ∀ u v : ℝ, Continuous fun s => -1 + payoff u v (x (max s 0)) := by
    intro u v
    have hm : Continuous fun s : ℝ => max s 0 := by fun_prop
    have : Continuous fun s => x (max s 0) := hxc.comp_continuous hm fun s => le_max_right s 0
    unfold payoff
    exact continuous_const.add ((continuous_const.mul this).add
      (continuous_const.mul (continuous_const.sub this)))
  have key : ∀ n : ℕ, ∀ s ∈ Icc (-r) (n * k), x s ∈ Icc 0 1 ∧ 0 ≤ p s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [Nat.cast_zero, zero_mul] at hs
      exact ⟨h.eqOn_freq hs ▸ hφx s hs, h.eqOn_size hs ▸ hφp s hs⟩
    | succ n ih =>
      have hnk : (0 : ℝ) ≤ n * k := by positivity
      have hn1 : ((n + 1 : ℕ) : ℝ) * k = n * k + k := by push_cast; ring
      -- Each population is nonnegative on `[n k, (n + 1) k]`.
      have hnonneg : ∀ s ∈ Icc (n * k) ((n + 1 : ℕ) * k),
          0 ≤ x s * p s ∧ 0 ≤ (1 - x s) * p s := by
        intro s hs
        have hcontC : ContinuousOn (fun s => x s * p s) (Icc (n * k) s) :=
          (hxc.mul hpc).mono fun u hu => le_trans hnk hu.1
        have hcontD : ContinuousOn (fun s => (1 - x s) * p s) (Icc (n * k) s) :=
          ((continuousOn_const.sub hxc).mul hpc).mono fun u hu => le_trans hnk hu.1
        have hstart := ih (n * k) ⟨by linarith, le_rfl⟩
        -- A delayed term with positive delay reads the solution before `n k`.
        have hdel : ∀ τ, 0 ≤ τ → τ ≤ r → k ≤ τ → ∀ u ∈ Ico (n * k) s,
            x (u - τ) ∈ Icc 0 1 ∧ 0 ≤ p (u - τ) := fun τ _ hτr hkτ u hu =>
          ih (u - τ) ⟨by linarith [hu.1], by rw [hn1] at hs; linarith [hu.2, hs.2]⟩
        constructor
        · rcases hkC with hC | hC
          · have hC0 : τC = 0 := le_antisymm hC hτC
            refine nonneg_of_hasDerivWithinAt_eq_mul_add (hcoef a b) hcontC (A := fun _ => 0)
              (fun u hu => ?_) (fun _ _ => le_rfl) (mul_nonneg hstart.1.1 hstart.2) s
              ⟨hs.1, le_rfl⟩
            have hu0 : 0 ≤ u := hnk.trans hu.1
            convert h.hasDerivWithinAt_popC hu0 using 1
            rw [hC0, sub_zero, max_eq_left hu0]
            ring
          · refine nonneg_of_hasDerivWithinAt_eq_mul_add continuous_const hcontC
              (c := fun _ => -1)
              (A := fun u => x (u - τC) * p (u - τC) * payoff a b (x (u - τC)))
              (fun u hu => ?_) (fun u hu => ?_) (mul_nonneg hstart.1.1 hstart.2) s
              ⟨hs.1, le_rfl⟩
            · convert h.hasDerivWithinAt_popC (hnk.trans hu.1) using 1
              ring
            · obtain ⟨hx, hp⟩ := hdel τC hτC (le_max_left _ _) hC u hu
              exact mul_nonneg (mul_nonneg hx.1 hp) (payoff_nonneg ha hb hx)
        · rcases hkD with hD | hD
          · have hD0 : τD = 0 := le_antisymm hD hτD
            refine nonneg_of_hasDerivWithinAt_eq_mul_add (hcoef c d) hcontD (A := fun _ => 0)
              (fun u hu => ?_) (fun _ _ => le_rfl)
              (mul_nonneg (by linarith [hstart.1.2]) hstart.2) s ⟨hs.1, le_rfl⟩
            have hu0 : 0 ≤ u := hnk.trans hu.1
            convert h.hasDerivWithinAt_popD hu0 using 1
            rw [hD0, sub_zero, max_eq_left hu0]
            simp only [payoff]
            ring
          · refine nonneg_of_hasDerivWithinAt_eq_mul_add continuous_const hcontD
              (c := fun _ => -1)
              (A := fun u => (1 - x (u - τD)) * p (u - τD) * payoff c d (x (u - τD)))
              (fun u hu => ?_) (fun u hu => ?_)
              (mul_nonneg (by linarith [hstart.1.2]) hstart.2) s ⟨hs.1, le_rfl⟩
            · convert h.hasDerivWithinAt_popD (hnk.trans hu.1) using 1
              ring
            · obtain ⟨hx, hp⟩ := hdel τD hτD (le_max_right _ _) hD u hu
              exact mul_nonneg (mul_nonneg (by linarith [hx.2]) hp) (payoff_nonneg hc hd hx)
      intro s hs
      by_cases hsn : s ≤ n * k
      · exact ih s ⟨hs.1, hsn⟩
      push Not at hsn
      have hs0 : 0 ≤ s := hnk.trans hsn.le
      obtain ⟨h1, h2⟩ := hnonneg s ⟨hsn.le, hs.2⟩
      have hps := hpos s hs0
      exact ⟨⟨nonneg_of_mul_nonneg_left h1 hps, by nlinarith⟩, hps.le⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (t / k)
  rw [div_le_iff₀ hk] at hn
  exact ⟨(key n t ⟨by linarith, hn⟩).1, hpos t ht⟩

end Solution

/-! ### Well-posedness -/

section WellPosed

variable {a b c d τC τD : ℝ} {φx φp : ℝ → ℝ}

-- The history of `(p_C, p_D)`.
private noncomputable def popHistory (φx φp : ℝ → ℝ) : ℝ → Fin 2 → ℝ := fun s =>
  ![φx s * φp s, (1 - φx s) * φp s]

private theorem delays_mem (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) :
    ∀ j, 0 ≤ (![τC, τD] : Fin 2 → ℝ) j ∧ (![τC, τD] : Fin 2 → ℝ) j ≤ max τC τD := by
  intro j
  fin_cases j
  · exact ⟨hτC, le_max_left _ _⟩
  · exact ⟨hτD, le_max_right _ _⟩

/- A solution with `0 ≤ x ≤ 1` and `p > 0` gives a solution `(x p, (1 - x) p)` of the population
equation. -/
private theorem IsSolution.isDelaySolution {x p : ℝ → ℝ}
    (h : IsSolution a b c d τC τD φx φp x p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD)
    (hφx : ∀ s ∈ Icc (-max τC τD) 0, φx s ∈ Icc 0 1)
    (hφp : ∀ s ∈ Icc (-max τC τD) 0, 0 ≤ φp s) :
    IsDelaySolution (popField a b c d) ![τC, τD] (max τC τD) (popHistory φx φp)
      fun s => ![x s * p s, (1 - x s) * p s] := by
  have hmem : ∀ s, -max τC τD ≤ s → x s ∈ Icc 0 1 ∧ 0 ≤ p s := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · exact ⟨h.eqOn_freq ⟨hs, hs0⟩ ▸ hφx s ⟨hs, hs0⟩, h.eqOn_size ⟨hs, hs0⟩ ▸ hφp s ⟨hs, hs0⟩⟩
    · obtain ⟨h1, h2⟩ := h.mem_Icc_and_pos ha hb hc hd hτC hτD hφx hφp (le_of_not_ge hs0)
      exact ⟨h1, h2.le⟩
  refine ⟨fun s hs => ?_, ?_, fun t ht => ?_⟩
  · simp only [popHistory, h.eqOn_freq hs, h.eqOn_size hs]
  · refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact h.continuousOn_freq.mul h.continuousOn_size
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (continuousOn_const.sub h.continuousOn_freq).mul h.continuousOn_size
  · have hM : 0 ≤ max τC τD := le_max_of_le_left hτC
    have hC := hmem (t - τC) (by linarith [le_max_left τC τD])
    have hD := hmem (t - τD) (by linarith [le_max_right τC τD])
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    · simp only [popField, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        birthC_eq hC.1 hC.2]
      exact h.hasDerivWithinAt_popC ht
    · simp only [popField, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        birthD_eq hD.1 hD.2]
      exact h.hasDerivWithinAt_popD ht

/- Uniqueness: for nonnegative payoffs and delays and a history with `0 ≤ φ_x ≤ 1` and
`φ_p ≥ 0` on `[-τ_M, 0]`, two solutions with that history agree on `[-τ_M, ∞)`. -/
theorem IsSolution.eqOn {x₁ p₁ x₂ p₂ : ℝ → ℝ} (h₁ : IsSolution a b c d τC τD φx φp x₁ p₁)
    (h₂ : IsSolution a b c d τC τD φx φp x₂ p₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD)
    (hφx : ∀ s ∈ Icc (-max τC τD) 0, φx s ∈ Icc 0 1)
    (hφp : ∀ s ∈ Icc (-max τC τD) 0, 0 ≤ φp s) :
    EqOn x₁ x₂ (Ici (-max τC τD)) ∧ EqOn p₁ p₂ (Ici (-max τC τD)) := by
  have hM : 0 ≤ max τC τD := le_max_of_le_left hτC
  have heq := (h₁.isDelaySolution ha hb hc hd hτC hτD hφx hφp).eqOn hM (delays_mem hτC hτD)
    (lipschitzWith_popField a b c d) (h₂.isDelaySolution ha hb hc hd hτC hτD hφx hφp)
  have hp : EqOn p₁ p₂ (Ici (-max τC τD)) := by
    intro s hs
    have h0 := congrFun (heq hs) 0
    have h1 := congrFun (heq hs) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  refine ⟨fun s hs => ?_, hp⟩
  by_cases hs0 : s ≤ 0
  · rw [h₁.eqOn_freq ⟨hs, hs0⟩, h₂.eqOn_freq ⟨hs, hs0⟩]
  · have hs0' : 0 ≤ s := le_of_not_ge hs0
    have h0 := congrFun (heq hs) 0
    simp only [Matrix.cons_val_zero] at h0
    have hps := (h₁.mem_Icc_and_pos ha hb hc hd hτC hτD hφx hφp hs0').2
    rw [hp hs] at h0 hps
    exact mul_right_cancel₀ hps.ne' h0

/- Existence: for nonnegative payoffs and delays and a history continuous on `[-τ_M, 0]`
with `0 ≤ φ_x ≤ 1`, `φ_p ≥ 0` and `φ_p(0) > 0`, there is a solution. -/
theorem exists_isSolution (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hτC : 0 ≤ τC)
    (hτD : 0 ≤ τD) (hφxc : ContinuousOn φx (Icc (-max τC τD) 0))
    (hφpc : ContinuousOn φp (Icc (-max τC τD) 0))
    (hφx : ∀ s ∈ Icc (-max τC τD) 0, φx s ∈ Icc 0 1)
    (hφp : ∀ s ∈ Icc (-max τC τD) 0, 0 ≤ φp s) (hφp0 : 0 < φp 0) :
    ∃ x p, IsSolution a b c d τC τD φx φp x p := by
  set r := max τC τD with hr
  have hM : 0 ≤ r := le_max_of_le_left hτC
  have h0mem : (0 : ℝ) ∈ Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hψ : ContinuousOn (popHistory φx φp) (Icc (-r) 0) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · simp only [popHistory, Fin.zero_eta, Matrix.cons_val_zero]
      exact hφxc.mul hφpc
    · simp only [popHistory, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (continuousOn_const.sub hφxc).mul hφpc
  obtain ⟨y, hyc, hy⟩ := exists_isDelaySolution hM (delays_mem hτC hτD)
    (continuous_popField a b c d) (lipschitzWith_popField a b c d) hψ
  set yC : ℝ → ℝ := fun t => y t 0 with hyC
  set yD : ℝ → ℝ := fun t => y t 1 with hyD
  have hyCc : Continuous yC := (continuous_apply 0).comp hyc
  have hyDc : Continuous yD := (continuous_apply 1).comp hyc
  have hdC : ∀ t, 0 ≤ t → HasDerivWithinAt yC (-yC t + birthC a b (y (t - τC))) (Ici t) t := by
    intro t ht
    simpa [popField] using hasDerivWithinAt_pi.1 (hy.hasDerivWithinAt t ht) 0
  have hdD : ∀ t, 0 ≤ t → HasDerivWithinAt yD (-yD t + birthD c d (y (t - τD))) (Ici t) t := by
    intro t ht
    simpa [popField] using hasDerivWithinAt_pi.1 (hy.hasDerivWithinAt t ht) 1
  have hy0 : y 0 = popHistory φx φp 0 := hy.eqOn_history h0mem
  have hyC0 : yC 0 = φx 0 * φp 0 := by simp [hyC, hy0, popHistory]
  have hyD0 : yD 0 = (1 - φx 0) * φp 0 := by simp [hyD, hy0, popHistory]
  have hφx0 := hφx 0 h0mem
  -- The populations stay nonnegative, and their sum positive.
  have hCnn : ∀ t, 0 ≤ t → 0 ≤ yC t := fun t ht =>
    nonneg_of_hasDerivWithinAt_eq_mul_add continuous_const hyCc.continuousOn (c := fun _ => -1)
      (fun s hs => (hdC s hs.1).congr_deriv (by ring)) (fun s _ => birthC_nonneg ha hb _)
      (by rw [hyC0]; exact mul_nonneg hφx0.1 hφp0.le) t ⟨ht, le_rfl⟩
  have hDnn : ∀ t, 0 ≤ t → 0 ≤ yD t := fun t ht =>
    nonneg_of_hasDerivWithinAt_eq_mul_add continuous_const hyDc.continuousOn (c := fun _ => -1)
      (fun s hs => (hdD s hs.1).congr_deriv (by ring)) (fun s _ => birthD_nonneg hc hd _)
      (by rw [hyD0]; exact mul_nonneg (by linarith [hφx0.2]) hφp0.le) t ⟨ht, le_rfl⟩
  set P : ℝ → ℝ := fun t => yC t + yD t with hP
  have hP0 : P 0 = φp 0 := by simp only [hP, hyC0, hyD0]; ring
  have hPpos : ∀ t, 0 ≤ t → 0 < P t := by
    intro t ht
    have hE : ∀ s, HasDerivAt (fun s => P 0 * Real.exp (-s)) (-(P 0 * Real.exp (-s))) s :=
      fun s => by simpa using ((hasDerivAt_neg s).exp).const_mul (P 0)
    have hlow := nonneg_of_hasDerivWithinAt_eq_mul_add (u := fun s => P s - P 0 * Real.exp (-s))
      continuous_const ((hyCc.add hyDc).sub (by fun_prop)).continuousOn (c := fun _ => -1)
      (A := fun s => birthC a b (y (s - τC)) + birthD c d (y (s - τD)))
      (fun s hs => ((hdC s hs.1).add (hdD s hs.1)).sub (hE s).hasDerivWithinAt |>.congr_deriv
        (by ring))
      (fun s _ => add_nonneg (birthC_nonneg ha hb _) (birthD_nonneg hc hd _))
      (by simp) t ⟨ht, le_rfl⟩
    have : 0 < P 0 * Real.exp (-t) := mul_pos (hP0 ▸ hφp0) (Real.exp_pos _)
    linarith
  -- The frequency.
  set X : ℝ → ℝ := fun t => if t ≤ 0 then φx t else yC t / P t with hX
  have hXpos : ∀ t, 0 ≤ t → X t = yC t / P t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · simp only [hX, le_refl, ite_true, hyC0, hP0]
      field_simp
    · simp [hX, not_le.2 ht]
  have hXmem : ∀ t, 0 ≤ t → X t ∈ Icc 0 1 := by
    intro t ht
    rw [hXpos t ht]
    have hPt := hPpos t ht
    refine ⟨div_nonneg (hCnn t ht) hPt.le, (div_le_one hPt).2 ?_⟩
    linarith [hDnn t ht]
  -- `y` is `(X P, (1 - X) P)` on `[-τ_M, ∞)`.
  have hyXP : ∀ s, -r ≤ s → y s = ![X s * P s, (1 - X s) * P s] := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · have hys := hy.eqOn_history ⟨hs, hs0⟩
      have hPs : P s = φp s := by
        simp only [hP, hyC, hyD, hys, popHistory, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hys, hPs]
      simp [hX, hs0, popHistory]
    · have hs0' : 0 ≤ s := le_of_not_ge hs0
      have hPs := hPpos s hs0'
      rw [hXpos s hs0']
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        field_simp
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp
        simp only [hP, hyC, hyD]
        ring
  have hmemXP : ∀ s, -r ≤ s → X s ∈ Icc 0 1 ∧ 0 ≤ P s := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · have hys := hy.eqOn_history ⟨hs, hs0⟩
      have hPs : P s = φp s := by
        simp only [hP, hyC, hyD, hys, popHistory, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      simp only [hX, hs0, ite_true, hPs]
      exact ⟨hφx s ⟨hs, hs0⟩, hφp s ⟨hs, hs0⟩⟩
    · exact ⟨hXmem s (le_of_not_ge hs0), (hPpos s (le_of_not_ge hs0)).le⟩
  have hbC : ∀ s, -r ≤ s → birthC a b (y s) = X s * P s * payoff a b (X s) := by
    intro s hs
    rw [hyXP s hs, birthC_eq (hmemXP s hs).1 (hmemXP s hs).2]
  have hbD : ∀ s, -r ≤ s → birthD c d (y s) = (1 - X s) * P s * payoff c d (X s) := by
    intro s hs
    rw [hyXP s hs, birthD_eq (hmemXP s hs).1 (hmemXP s hs).2]
  have hXcont : ContinuousOn X (Ici (-r)) := by
    have h1 : ContinuousOn X (Icc (-r) 0) :=
      hφxc.congr fun s hs => by simp [hX, hs.2]
    have h2 : ContinuousOn X (Ici 0) :=
      (hyCc.continuousOn.div (hyCc.add hyDc).continuousOn fun s hs => (hPpos s hs).ne').congr
        fun s hs => hXpos s hs
    have hu : Ici (-r) = Icc (-r) 0 ∪ Ici 0 := by
      ext s
      simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro hs; by_cases hs0 : s ≤ 0
        · exact Or.inl ⟨hs, hs0⟩
        · exact Or.inr (le_of_not_ge hs0)
      · rintro (hs | hs)
        · exact hs.1
        · linarith
    rw [hu]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  refine ⟨X, P, ⟨fun s hs => by simp [hX, hs.2], fun s hs => ?_, hXcont,
    (hyCc.add hyDc).continuousOn, fun t ht => (hPpos t ht).ne', fun t ht => ?_, fun t ht => ?_⟩⟩
  · have hys := hy.eqOn_history hs
    simp only [hP, hyC, hyD, hys, popHistory, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hPt := hPpos t ht
    have hC := hbC (t - τC) (by linarith [le_max_left τC τD])
    have hD := hbD (t - τD) (by linarith [le_max_right τC τD])
    have hquot := (hdC t ht).div ((hdC t ht).add (hdD t ht)) hPt.ne'
    refine (hquot.congr_of_mem (fun s hs => hXpos s (ht.trans hs)) (mem_Ici.2 le_rfl)).congr_deriv
      ?_
    rw [← hC, ← hD, hXpos t ht]
    have hPt' : yC t + yD t ≠ 0 := hPt.ne'
    simp only [hP, Pi.add_apply]
    field_simp
    ring
  · have hC := hbC (t - τC) (by linarith [le_max_left τC τD])
    have hD := hbD (t - τD) (by linarith [le_max_right τC τD])
    refine ((hdC t ht).add (hdD t ht)).congr_deriv ?_
    rw [← hC, ← hD]
    simp only [hP]
    ring

/-- **Well-posedness of the replicator dynamics with strategy-dependent time delays.** Let the
payoffs `a, b, c, d` and the delays `τ_C, τ_D` be nonnegative, `τ_M = max τ_C τ_D`, and let the
history `(φ_x, φ_p)` be continuous on `[-τ_M, 0]`, with `0 ≤ φ_x ≤ 1` and `φ_p ≥ 0` there and
`φ_p(0) > 0`. Then the system has a solution `(x, p)`, with `0 ≤ x(t) ≤ 1` and `p(t) > 0` for
every `t ≥ 0`, and every solution with that history agrees with it on `[-τ_M, ∞)`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.A, Proposition 1, which
assumes continuous nonnegative initial functions; the proof here is the step method of its
proof. -/
theorem wellPosed (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hτC : 0 ≤ τC)
    (hτD : 0 ≤ τD) (hφxc : ContinuousOn φx (Icc (-max τC τD) 0))
    (hφpc : ContinuousOn φp (Icc (-max τC τD) 0))
    (hφx : ∀ s ∈ Icc (-max τC τD) 0, φx s ∈ Icc 0 1)
    (hφp : ∀ s ∈ Icc (-max τC τD) 0, 0 ≤ φp s) (hφp0 : 0 < φp 0) :
    ∃ x p, IsSolution a b c d τC τD φx φp x p ∧
      (∀ t, 0 ≤ t → x t ∈ Icc 0 1 ∧ 0 < p t) ∧
      ∀ x' p', IsSolution a b c d τC τD φx φp x' p' →
        EqOn x' x (Ici (-max τC τD)) ∧ EqOn p' p (Ici (-max τC τD)) := by
  obtain ⟨x, p, h⟩ := exists_isSolution ha hb hc hd hτC hτD hφxc hφpc hφx hφp hφp0
  exact ⟨x, p, h, fun t ht => h.mem_Icc_and_pos ha hb hc hd hτC hτD hφx hφp ht,
    fun x' p' h' => h'.eqOn h ha hb hc hd hτC hτD hφx hφp⟩

end WellPosed

/-! ### Stationary frequencies -/

/-- **Stationary-state function of the replicator dynamics with strategy-dependent delays.** For
payoffs `a, b, c, d` and delays `τ_C, τ_D`, with `U_C(x) = a x + b (1 - x)` and
`U_D(x) = c x + d (1 - x)`, it is
`F(x) = (τ_C - τ_D)⁻¹ log (U_C(x) / U_D(x)) + 1 - U_D(x) ^ (τ_C / (τ_C - τ_D)) /`
`U_C(x) ^ (τ_D / (τ_C - τ_D))`. It is defined for all real arguments, with Lean's conventions
`y / 0 = 0`, `Real.log 0 = 0` and `Real.log y = Real.log |y|`, and Lean's real powers
(`Real.rpow`); the formula of the source is the case `τ_C ≠ τ_D` and `U_C(x), U_D(x) > 0`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, equation (13). -/
noncomputable def stationaryFunction (a b c d τC τD x : ℝ) : ℝ :=
  1 / (τC - τD) * Real.log (payoff a b x / payoff c d x) + 1 -
    payoff c d x ^ (τC / (τC - τD)) / payoff a b x ^ (τD / (τC - τD))

/-- **Growth rate at a frequency under strategy-dependent delays.** For payoffs `a, b, c, d` and
delays `τ_C, τ_D`, the growth rate at the frequency `x` is
`λ(x) = (τ_C - τ_D)⁻¹ log (U_C(x) / U_D(x))`, with `U_C(x) = a x + b (1 - x)` and
`U_D(x) = c x + d (1 - x)`. It is defined for all real arguments, with Lean's conventions
`y / 0 = 0`, `Real.log 0 = 0` and `Real.log y = Real.log |y|`; the formula of the source is the
case `τ_C ≠ τ_D` and `U_C(x), U_D(x) > 0`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, Proposition 2. -/
noncomputable def growthRate (a b c d τC τD x : ℝ) : ℝ :=
  1 / (τC - τD) * Real.log (payoff a b x / payoff c d x)

/-- **Stationary frequency of the replicator dynamics with strategy-dependent delays.** For
payoffs `a, b, c, d` and delays `τ_C, τ_D`, a frequency `xbar` is stationary when some solution,
for some history, has frequency `x(t) = xbar` at every time `t ≥ 0`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B (a stationary frequency
`x(t) = x̄` for all `t ≥ 0` and a suitable population size `p(t)`). -/
def IsStationaryFrequency (a b c d τC τD xbar : ℝ) : Prop :=
  ∃ φx φp x p : ℝ → ℝ, IsSolution a b c d τC τD φx φp x p ∧ ∀ t, 0 ≤ t → x t = xbar

section Stationary

variable {a b c d τC τD : ℝ}

-- The power term of `F` is `U_D(x) e^{-λ τ_D}`.
theorem rpow_div_rpow_eq (hτ : τC ≠ τD) {x : ℝ} (hC : 0 < payoff a b x)
    (hD : 0 < payoff c d x) :
    payoff c d x ^ (τC / (τC - τD)) / payoff a b x ^ (τD / (τC - τD)) =
      payoff c d x * Real.exp (-(growthRate a b c d τC τD x * τD)) := by
  have hs : τC - τD ≠ 0 := sub_ne_zero.2 hτ
  have hD' : ∀ y, payoff c d x * Real.exp y = Real.exp (Real.log (payoff c d x) + y) :=
    fun y => by rw [Real.exp_add, Real.exp_log hD]
  rw [Real.rpow_def_of_pos hD, Real.rpow_def_of_pos hC, ← Real.exp_sub, hD', growthRate,
    Real.log_div hC.ne' hD.ne']
  congr 1
  field_simp
  ring

-- At a frequency with positive payoffs, `U_C e^{-λ τ_C} = U_D e^{-λ τ_D}`.
theorem payoff_mul_exp_eq (hτ : τC ≠ τD) {x : ℝ} (hC : 0 < payoff a b x)
    (hD : 0 < payoff c d x) :
    payoff a b x * Real.exp (-(growthRate a b c d τC τD x * τC)) =
      payoff c d x * Real.exp (-(growthRate a b c d τC τD x * τD)) := by
  have hs : τC - τD ≠ 0 := sub_ne_zero.2 hτ
  have hC' : ∀ y, payoff a b x * Real.exp y = Real.exp (Real.log (payoff a b x) + y) :=
    fun y => by rw [Real.exp_add, Real.exp_log hC]
  have hD' : ∀ y, payoff c d x * Real.exp y = Real.exp (Real.log (payoff c d x) + y) :=
    fun y => by rw [Real.exp_add, Real.exp_log hD]
  rw [hC', hD', growthRate, Real.log_div hC.ne' hD.ne']
  congr 1
  field_simp
  ring

-- `F(x) = λ(x) + 1 - U_D(x) e^{-λ(x) τ_D}`.
theorem stationaryFunction_eq (hτ : τC ≠ τD) {x : ℝ} (hC : 0 < payoff a b x)
    (hD : 0 < payoff c d x) :
    stationaryFunction a b c d τC τD x = growthRate a b c d τC τD x + 1 -
      payoff c d x * Real.exp (-(growthRate a b c d τC τD x * τD)) := by
  rw [stationaryFunction, rpow_div_rpow_eq hτ hC hD, growthRate]

/-- **Exponential solutions at a zero of the stationary-state function.** Let `τ_C ≠ τ_D`, and let
`xbar` have positive payoffs `U_C(xbar) = a xbar + b (1 - xbar) > 0` and
`U_D(xbar) = c xbar + d (1 - xbar) > 0` and be a zero of the stationary-state function `F`
(`stationaryFunction`), with growth rate `λ = (τ_C - τ_D)⁻¹ log (U_C(xbar) / U_D(xbar))`. Then for
every `p₀ ≠ 0` the functions `x(t) = xbar` and `p(t) = p₀ e^{λ t}` solve the system, with the
history given by the same formulas on `[-τ_M, 0]`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, Proposition 2. -/
theorem isSolution_stationary (hτ : τC ≠ τD) {xbar p₀ : ℝ} (hC : 0 < payoff a b xbar)
    (hD : 0 < payoff c d xbar) (hF : stationaryFunction a b c d τC τD xbar = 0) (hp₀ : p₀ ≠ 0) :
    IsSolution a b c d τC τD (fun _ => xbar)
      (fun t => p₀ * Real.exp (growthRate a b c d τC τD xbar * t)) (fun _ => xbar)
      (fun t => p₀ * Real.exp (growthRate a b c d τC τD xbar * t)) := by
  set γ := growthRate a b c d τC τD xbar with hγ
  have hEq := payoff_mul_exp_eq hτ hC hD
  rw [← hγ] at hEq
  have hF' : payoff c d xbar * Real.exp (-(γ * τD)) = γ + 1 := by
    rw [stationaryFunction_eq hτ hC hD, ← hγ] at hF
    linarith
  have hsplit : ∀ t τ, Real.exp (γ * (t - τ)) = Real.exp (γ * t) * Real.exp (-(γ * τ)) :=
    fun t τ => by rw [← Real.exp_add]; congr 1; ring
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, continuousOn_const,
    (by fun_prop : Continuous fun t => p₀ * Real.exp (γ * t)).continuousOn,
    fun t _ => mul_ne_zero hp₀ (Real.exp_pos _).ne', fun t _ => ?_, fun t _ => ?_⟩
  · convert hasDerivWithinAt_const t (Ici t) xbar using 1
    rw [div_eq_zero_iff]
    left
    rw [hsplit, hsplit]
    linear_combination (xbar * p₀ * Real.exp (γ * t) * (1 - xbar)) * hEq
  · have hd : HasDerivAt (fun t => p₀ * Real.exp (γ * t)) (p₀ * (Real.exp (γ * t) * (γ * 1))) t :=
      (((hasDerivAt_id t).const_mul γ).exp).const_mul p₀
    convert hd.hasDerivWithinAt using 1
    rw [hsplit, hsplit]
    linear_combination (xbar * p₀ * Real.exp (γ * t)) * hEq + (p₀ * Real.exp (γ * t)) * hF'

-- For a solution with frequency `xbar ∈ (0, 1)` from time `0` on, at every `t ≥ τ_M`:
-- the balance `p(t - τ_C) U_C = p(t - τ_D) U_D` and `p'(t) = -p(t) + U_C p(t - τ_C)`.
theorem IsSolution.balance {φx φp x p : ℝ → ℝ} (h : IsSolution a b c d τC τD φx φp x p)
    (hτC : 0 ≤ τC) {xbar : ℝ} (hx : xbar ∈ Ioo 0 1)
    (hconst : ∀ t, 0 ≤ t → x t = xbar) {t : ℝ} (ht : max τC τD ≤ t) :
    p (t - τC) * payoff a b xbar = p (t - τD) * payoff c d xbar ∧
      HasDerivWithinAt p (-p t + payoff a b xbar * p (t - τC)) (Ici t) t := by
  have ht0 : 0 ≤ t := (le_max_of_le_left hτC).trans ht
  have htC : 0 ≤ t - τC := by linarith [le_max_left τC τD]
  have htD : 0 ≤ t - τD := by linarith [le_max_right τC τD]
  have h1 := h.hasDerivWithinAt_freq t ht0
  have h2 : HasDerivWithinAt x 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) xbar).congr_of_mem (fun s hs => hconst s (ht0.trans hs))
      (mem_Ici.2 le_rfl)
  have huniq := (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2
  rw [hconst _ htC, hconst _ htD, hconst t ht0, div_eq_zero_iff,
    or_iff_left (h.size_ne_zero t ht0)] at huniq
  have hx0 : xbar * (1 - xbar) ≠ 0 := mul_ne_zero hx.1.ne' (by linarith [hx.2])
  have hbal : p (t - τC) * payoff a b xbar = p (t - τD) * payoff c d xbar := by
    have : xbar * (1 - xbar) * (p (t - τC) * payoff a b xbar - p (t - τD) * payoff c d xbar) = 0 :=
      by linear_combination huniq
    linarith [(mul_eq_zero.1 this).resolve_left hx0]
  refine ⟨hbal, ?_⟩
  have h3 := h.hasDerivWithinAt_size t ht0
  rw [hconst _ htC, hconst _ htD] at h3
  convert h3 using 1
  linear_combination (1 - xbar) * hbal

/-- **Stationary frequencies are zeros of `F`, and populations there grow at the rate `λ`.** Let
`τ_C, τ_D ≥ 0` with `τ_C ≠ τ_D`, and let `xbar ∈ (0, 1)` have positive payoffs
`U_C(xbar) = a xbar + b (1 - xbar) > 0` and `U_D(xbar) = c xbar + d (1 - xbar) > 0`. If a solution
(for any history) has frequency `x(t) = xbar` for every `t ≥ 0`, then `F(xbar) = 0` for the
stationary-state function `F` (`stationaryFunction`), and with the growth rate
`λ = (τ_C - τ_D)⁻¹ log (U_C(xbar) / U_D(xbar))` (`growthRate`) there are `m > 0` and `M` with
`m e^{λ t} ≤ |p(t)| ≤ M e^{λ t}` for every `t ≥ 0`. In particular `|p(t)| → ∞` (exponential
growth) when `λ > 0`, and `p(t) → 0` (extinction) when `λ < 0`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, equations (10)–(13) and
the remark after Proposition 2, which derive `F(x̄) = 0` for an exponential `p`; here `p` is any
solution, and `e^{-λ t} p(t)` is periodic with period `|τ_C - τ_D|`. -/
theorem IsSolution.stationary {φx φp x p : ℝ → ℝ} (h : IsSolution a b c d τC τD φx φp x p)
    (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC ≠ τD) {xbar : ℝ} (hx : xbar ∈ Ioo 0 1)
    (hC : 0 < payoff a b xbar) (hD : 0 < payoff c d xbar) (hconst : ∀ t, 0 ≤ t → x t = xbar) :
    stationaryFunction a b c d τC τD xbar = 0 ∧
      (∃ m M, 0 < m ∧ ∀ t, 0 ≤ t →
        m * Real.exp (growthRate a b c d τC τD xbar * t) ≤ |p t| ∧
          |p t| ≤ M * Real.exp (growthRate a b c d τC τD xbar * t)) ∧
      (0 < growthRate a b c d τC τD xbar → Tendsto (fun t => |p t|) atTop atTop) ∧
      (growthRate a b c d τC τD xbar < 0 → Tendsto p atTop (𝓝 0)) := by
  set γ := growthRate a b c d τC τD xbar with hγ
  have hpc : ContinuousOn p (Ici 0) := h.continuousOn_size.mono fun s hs => by
    simp only [mem_Ici] at hs ⊢; linarith [le_max_left τC τD]
  have hbal := fun t ht => (h.balance hτC hx hconst (t := t) ht).1
  have hsize := fun t ht => (h.balance hτC hx hconst (t := t) ht).2
  have hEq := payoff_mul_exp_eq hτ hC hD
  rw [← hγ] at hEq
  have hratio : Real.exp (γ * (τC - τD)) = payoff a b xbar / payoff c d xbar := by
    rw [hγ, growthRate]
    rw [show 1 / (τC - τD) * Real.log (payoff a b xbar / payoff c d xbar) * (τC - τD) =
      Real.log (payoff a b xbar / payoff c d xbar) by field_simp [sub_ne_zero.2 hτ]]
    exact Real.exp_log (div_pos hC hD)
  -- The quasi-periodicity and the scalar delay equation, in both cases.
  obtain ⟨T, hT, K, τ', hτ', hper, hd, hK⟩ : ∃ T > 0, ∃ K τ', 0 ≤ τ' ∧
      (∀ s, 0 ≤ s → p (s + T) = Real.exp (γ * T) * p s) ∧
      (∀ t, τ' ≤ t → HasDerivWithinAt p (-p t + K * p (t - τ')) (Ici t) t) ∧
      K * Real.exp (-(γ * τ')) = payoff c d xbar * Real.exp (-(γ * τD)) := by
    rcases lt_or_gt_of_ne hτ with hlt | hgt
    · refine ⟨τD - τC, by linarith, payoff c d xbar, τD, hτD, fun s hs => ?_, fun t ht => ?_,
        rfl⟩
      · have hb := hbal (s + τD) (by rw [max_eq_right hlt.le]; linarith)
        rw [show s + τD - τC = s + (τD - τC) by ring, add_sub_cancel_right] at hb
        have hr : Real.exp (γ * (τD - τC)) = payoff c d xbar / payoff a b xbar := by
          rw [show γ * (τD - τC) = -(γ * (τC - τD)) by ring, Real.exp_neg, hratio, inv_div]
        rw [hr]
        field_simp
        linarith
      · have hmax : max τC τD = τD := max_eq_right hlt.le
        have hb := hbal t (by rw [hmax]; exact ht)
        convert hsize t (by rw [hmax]; exact ht) using 1
        linarith
    · refine ⟨τC - τD, by linarith, payoff a b xbar, τC, hτC, fun s hs => ?_, fun t ht => ?_, hEq⟩
      · have hb := hbal (s + τC) (by rw [max_eq_left hgt.le]; linarith)
        rw [add_sub_cancel_right, show s + τC - τD = s + (τC - τD) by ring] at hb
        rw [hratio]
        field_simp
        linarith
      · exact hsize t (by rw [max_eq_left hgt.le]; exact ht)
  refine ⟨?_, ?_⟩
  · have hroot := add_one_eq_mul_exp_of_add_period hT hτ' hpc (fun s hs => h.size_ne_zero s hs)
      hper hd
    rw [stationaryFunction_eq hτ hC hD, ← hγ, ← hK]
    linarith
  obtain ⟨m, M, hm, hbound⟩ := exists_mul_exp_le_of_add_period hT (p := fun t => |p t|)
    (continuous_abs.comp_continuousOn hpc)
    (fun s hs => abs_pos.2 (h.size_ne_zero s hs))
    (fun s hs => by rw [hper s hs, abs_mul, abs_of_pos (Real.exp_pos _)])
  refine ⟨⟨m, M, hm, hbound⟩, fun hγ0 => ?_, fun hγ0 => ?_⟩
  · refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ0)).const_mul_atTop hm)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hbound t ht).1
  · have hlim : Tendsto (fun t => M * Real.exp (γ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hγ0)).const_mul M
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hbound t ht).2

/-- **Interior stationary frequencies are the zeros of the stationary-state function.** Let
`τ_C, τ_D ≥ 0` with `τ_C ≠ τ_D`, and let `xbar ∈ (0, 1)` have positive payoffs
`U_C(xbar) = a xbar + b (1 - xbar) > 0` and `U_D(xbar) = c xbar + d (1 - xbar) > 0` (as it does
for positive payoffs `a, b, c, d`). Then `xbar` is a stationary frequency if and only if
`F(xbar) = 0` for the stationary-state function `F` (`stationaryFunction`).

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, equations (10)–(13) and
Proposition 2. -/
theorem isStationaryFrequency_iff (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC ≠ τD) {xbar : ℝ}
    (hx : xbar ∈ Ioo 0 1) (hC : 0 < payoff a b xbar) (hD : 0 < payoff c d xbar) :
    IsStationaryFrequency a b c d τC τD xbar ↔ stationaryFunction a b c d τC τD xbar = 0 :=
  ⟨fun ⟨_, _, _, _, h, hconst⟩ => (h.stationary hτC hτD hτ hx hC hD hconst).1,
    fun hF => ⟨_, _, _, _, isSolution_stationary hτ hC hD hF one_ne_zero, fun _ _ => rfl⟩⟩

end Stationary

/-! ### Equal delays and the undelayed replicator dynamics -/

section EqualDelays

variable {a b c d : ℝ}

-- With equal delays, a frequency `xbar ∈ (0, 1)` with `U_C(xbar) ≥ 0` is stationary iff it
-- equalizes the payoffs.
theorem isStationaryFrequency_iff_payoff_eq {τ xbar : ℝ} (hτ : 0 ≤ τ) (hx : xbar ∈ Ioo 0 1)
    (hU : 0 ≤ payoff a b xbar) :
    IsStationaryFrequency a b c d τ τ xbar ↔ payoff a b xbar = payoff c d xbar := by
  constructor
  · rintro ⟨φx, φp, x, p, h, hconst⟩
    have hb := (h.balance hτ hx hconst (t := τ) (by rw [max_self])).1
    rw [sub_self] at hb
    exact mul_left_cancel₀ (h.size_ne_zero 0 le_rfl) hb
  · intro hCD
    set U := payoff a b xbar with hUdef
    -- A real root `μ` of `μ + 1 = U e^{-μ τ}`.
    obtain ⟨μ, -, hμ⟩ : (0 : ℝ) ∈ (fun μ : ℝ => μ + 1 - U * Real.exp (-(μ * τ))) '' Icc (-1) U := by
      have hcont : ContinuousOn (fun μ : ℝ => μ + 1 - U * Real.exp (-(μ * τ))) (Icc (-1) U) :=
        (by fun_prop : Continuous fun μ : ℝ => μ + 1 - U * Real.exp (-(μ * τ))).continuousOn
      refine intermediate_value_Icc (by linarith) hcont ⟨?_, ?_⟩
      · have : 0 ≤ U * Real.exp (-(-1 * τ)) := mul_nonneg hU (Real.exp_pos _).le
        linarith
      · have hE : Real.exp (-(U * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have : U * Real.exp (-(U * τ)) ≤ U := by nlinarith [Real.exp_pos (-(U * τ))]
        linarith
    simp only at hμ
    have hsplit : ∀ t, Real.exp (μ * (t - τ)) = Real.exp (μ * t) * Real.exp (-(μ * τ)) :=
      fun t => by rw [← Real.exp_add]; congr 1; ring
    refine ⟨fun _ => xbar, fun t => Real.exp (μ * t), fun _ => xbar, fun t => Real.exp (μ * t),
      ⟨fun _ _ => rfl, fun _ _ => rfl, continuousOn_const,
        (by fun_prop : Continuous fun t => Real.exp (μ * t)).continuousOn,
        fun t _ => (Real.exp_pos _).ne', fun t _ => ?_, fun t _ => ?_⟩, fun _ _ => rfl⟩
    · convert hasDerivWithinAt_const t (Ici t) xbar using 1
      rw [← hCD]
      ring
    · have hd : HasDerivAt (fun t => Real.exp (μ * t)) (Real.exp (μ * t) * (μ * 1)) t :=
        ((hasDerivAt_id t).const_mul μ).exp
      convert hd.hasDerivWithinAt using 1
      rw [← hCD, hsplit]
      linear_combination (-Real.exp (μ * t)) * hμ

-- Interior rest points of the replicator dynamics of `!![a, b; c, d]` equalize the payoffs.
theorem isRestPoint_iff_payoff_eq {xbar : ℝ} (hx : xbar ∈ Ioo 0 1) :
    Replicator.IsRestPoint (fun y => !![a, b; c, d] *ᵥ y) ![xbar, 1 - xbar] ↔
      payoff a b xbar = payoff c d xbar := by
  have hpos : ∀ i, 0 < (![xbar, 1 - xbar] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · simpa using hx.1
    · simpa using hx.2
  rw [Replicator.isRestPoint_iff hpos]
  have h0 : (!![a, b; c, d] *ᵥ ![xbar, 1 - xbar]) 0 = payoff a b xbar := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, payoff]
  have h1 : (!![a, b; c, d] *ᵥ ![xbar, 1 - xbar]) 1 = payoff c d xbar := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, payoff]
  have hm : Replicator.meanFitness (fun y => !![a, b; c, d] *ᵥ y) ![xbar, 1 - xbar] =
      xbar * payoff a b xbar + (1 - xbar) * payoff c d xbar := by
    simp only [Replicator.meanFitness, Fin.sum_univ_two, h0, h1]
    simp
  rw [Fin.forall_fin_two, h0, h1, hm]
  have hne : 1 - xbar ≠ 0 := by linarith [hx.2]
  constructor
  · rintro ⟨h, -⟩
    have : (1 - xbar) * (payoff a b xbar - payoff c d xbar) = 0 := by linear_combination h
    linarith [(mul_eq_zero.1 this).resolve_left hne]
  · intro h
    constructor <;> rw [h] <;> ring

-- Equal payoffs at `xbar` locate the mixed equilibrium.
theorem payoff_eq_iff {xbar : ℝ} (hden : b - d + c - a ≠ 0) :
    payoff a b xbar = payoff c d xbar ↔ xbar = (b - d) / (b - d + c - a) := by
  rw [eq_div_iff hden]
  unfold payoff
  constructor <;> intro h <;> linear_combination -h

/-- **Equal delays: stationary frequencies are the mixed equilibrium.** Let `τ_C = τ_D = τ ≥ 0`
(`τ = 0` is the model without delays), and let `xbar ∈ (0, 1)` with
`U_C(xbar) = a xbar + b (1 - xbar) ≥ 0` (as for nonnegative payoffs). Then `xbar` is a stationary
frequency if and only if the state `(xbar, 1 - xbar)` is a rest point of the replicator dynamics
`y_i' = y_i (f_i(y) - f̄(y))` with fitness `f(y) = A y`, `A = !![a, b; c, d]`. If moreover
`b - d + c - a ≠ 0`, this holds if and only if `xbar = (b - d) / (b - d + c - a)`, the mixed Nash
equilibrium. Neither condition involves `τ`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, equation (12) and the
mixed equilibrium `x*` for `τ_C = τ_D`. -/
theorem isStationaryFrequency_iff_isRestPoint {τ xbar : ℝ} (hτ : 0 ≤ τ) (hx : xbar ∈ Ioo 0 1)
    (hU : 0 ≤ payoff a b xbar) :
    (IsStationaryFrequency a b c d τ τ xbar ↔
      Replicator.IsRestPoint (fun y => !![a, b; c, d] *ᵥ y) ![xbar, 1 - xbar]) ∧
    (b - d + c - a ≠ 0 →
      (IsStationaryFrequency a b c d τ τ xbar ↔ xbar = (b - d) / (b - d + c - a))) := by
  rw [isStationaryFrequency_iff_payoff_eq hτ hx hU, isRestPoint_iff_payoff_eq hx]
  exact ⟨Iff.rfl, fun hden => payoff_eq_iff hden⟩

/-- **Zeros of `F` depend on the delays and on column shifts.** For the payoffs `a = 3e`, `b = e`,
`c = 1`, `d = 3` (`e = exp 1`), the frequency `1/2` is a zero of the stationary-state function `F`
(`stationaryFunction`) for the delays `(τ_C, τ_D) = (1, 0)` but not for `(2, 0)`, and it is no
longer a zero for `(1, 0)` once `2` is added to the first column of the payoff matrix
(`a = 3e + 2`, `c = 3`). In contrast, adding a constant `k` to the first column of any payoff
matrix changes no interior rest point of the replicator dynamics without delays.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Appendix, Section 1 (stationary states
depend on the delays, and adding a constant to a column of the payoff matrix changes them, unlike
for `τ_C = τ_D`); the example is derived here. -/
theorem stationaryFunction_examples :
    stationaryFunction (3 * Real.exp 1) (Real.exp 1) 1 3 1 0 (1 / 2) = 0 ∧
    stationaryFunction (3 * Real.exp 1) (Real.exp 1) 1 3 2 0 (1 / 2) ≠ 0 ∧
    stationaryFunction (3 * Real.exp 1 + 2) (Real.exp 1) (1 + 2) 3 1 0 (1 / 2) ≠ 0 ∧
    ∀ a b c d k xbar : ℝ, xbar ∈ Ioo 0 1 →
      (Replicator.IsRestPoint (fun y => !![a + k, b; c + k, d] *ᵥ y) ![xbar, 1 - xbar] ↔
        Replicator.IsRestPoint (fun y => !![a, b; c, d] *ᵥ y) ![xbar, 1 - xbar]) := by
  have he := Real.exp_pos 1
  have hC : payoff (3 * Real.exp 1) (Real.exp 1) (1 / 2) = 2 * Real.exp 1 := by
    unfold payoff; ring
  have hD : payoff 1 3 (1 / 2) = 2 := by unfold payoff; norm_num
  have hC' : payoff (3 * Real.exp 1 + 2) (Real.exp 1) (1 / 2) = 2 * Real.exp 1 + 1 := by
    unfold payoff; ring
  have hD' : payoff (1 + 2) 3 (1 / 2) = 3 := by unfold payoff; norm_num
  have hlog : Real.log (2 * Real.exp 1 / 2) = 1 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]
  refine ⟨?_, ?_, ?_, fun a b c d k xbar hx => ?_⟩
  · rw [stationaryFunction_eq one_ne_zero (by rw [hC]; positivity) (by rw [hD]; norm_num),
      growthRate, hC, hD, hlog]
    norm_num
  · rw [stationaryFunction_eq two_ne_zero (by rw [hC]; positivity) (by rw [hD]; norm_num),
      growthRate, hC, hD, hlog]
    norm_num
  · rw [stationaryFunction_eq one_ne_zero (by rw [hC']; positivity) (by rw [hD']; norm_num),
      growthRate, hC', hD']
    have hlt : Real.log ((2 * Real.exp 1 + 1) / 3) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have h1 := Real.exp_one_lt_d9
      have h2 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
      linarith
    norm_num
    linarith
  · rw [isRestPoint_iff_payoff_eq hx, isRestPoint_iff_payoff_eq hx]
    unfold payoff
    constructor <;> intro h <;> linear_combination h

end EqualDelays

/-! ### The stag hunt -/

section StagHunt

variable {a β τC τD : ℝ}

-- The stationary frequency of the stag hunt,
-- `(τ_D a β^{τ_C / (τ_C - τ_D)} / w)^{(τ_C - τ_D) / τ_D}`.
noncomputable def stagHuntFrequency (a β τC τD w : ℝ) : ℝ :=
  (τD * a * β ^ (τC / (τC - τD)) / w) ^ ((τC - τD) / τD)

-- In the stag hunt `!![a, 0; β a, β a]`, `U_C(x) = a x` and `U_D(x) = β a`.
theorem payoff_stagHunt_C (x : ℝ) : payoff a 0 x = a * x := by unfold payoff; ring

theorem payoff_stagHunt_D (x : ℝ) : payoff (β * a) (β * a) x = β * a := by unfold payoff; ring

-- The stag-hunt frequency for any `w` with `w e^w = τ_D β a e^{τ_D}`: positive, a zero of `F`,
-- the only positive one, and a stationary frequency when below `1`.
private theorem stagHunt_of_mul_exp {w : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC)
    (hτD : 0 < τD) (hτ : τC ≠ τD) (hwz' : w * Real.exp w = τD * β * a * Real.exp τD) :
    0 < stagHuntFrequency a β τC τD w ∧
      stationaryFunction a 0 (β * a) (β * a) τC τD (stagHuntFrequency a β τC τD w) = 0 ∧
      (∀ y, 0 < y → stationaryFunction a 0 (β * a) (β * a) τC τD y = 0 →
        y = stagHuntFrequency a β τC τD w) ∧
      (stagHuntFrequency a β τC τD w < 1 →
        IsStationaryFrequency a 0 (β * a) (β * a) τC τD (stagHuntFrequency a β τC τD w)) := by
  have hs : τC - τD ≠ 0 := sub_ne_zero.2 hτ
  set z := τD * β * a * Real.exp τD with hz
  have hz0 : 0 < z := by positivity
  have hw : 0 < w := by
    by_contra hneg
    push Not at hneg
    nlinarith [Real.exp_pos w]
  have hCp : ∀ y, 0 < y → 0 < payoff a 0 y := fun y hy => by
    rw [payoff_stagHunt_C]; positivity
  have hDp : ∀ y, 0 < payoff (β * a) (β * a) y := fun y => by
    rw [payoff_stagHunt_D]; positivity
  -- The growth rate: `λ(y) = (τ_C - τ_D)⁻¹ (log y - log β)`.
  have hlam : ∀ y, 0 < y → growthRate a 0 (β * a) (β * a) τC τD y =
      1 / (τC - τD) * (Real.log y - Real.log β) := by
    intro y hy
    rw [growthRate, payoff_stagHunt_C, payoff_stagHunt_D,
      show a * y / (β * a) = y / β by field_simp, Real.log_div hy.ne' hβ.ne']
  -- `F(y) = 0` iff `λ(y) + 1 = β a e^{-λ(y) τ_D}`.
  have hF : ∀ y, 0 < y → (stationaryFunction a 0 (β * a) (β * a) τC τD y = 0 ↔
      growthRate a 0 (β * a) (β * a) τC τD y + 1 -
        β * a * Real.exp (-(growthRate a 0 (β * a) (β * a) τC τD y * τD)) = 0) := by
    intro y hy
    rw [stationaryFunction_eq hτ (hCp y hy) (hDp y), payoff_stagHunt_D]
  set xbar := stagHuntFrequency a β τC τD w with hxbar
  have hB : 0 < τD * a * β ^ (τC / (τC - τD)) / w := by positivity
  have hxpos : 0 < xbar := Real.rpow_pos_of_pos hB _
  have hlogw : Real.log w + w = Real.log τD + Real.log β + Real.log a + τD := by
    have := congrArg Real.log hwz'
    rw [Real.log_mul hw.ne' (Real.exp_pos w).ne', Real.log_exp, hz,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) ha.ne', Real.log_mul hτD.ne' hβ.ne'] at this
    exact this
  have hlogB : Real.log (τD * a * β ^ (τC / (τC - τD)) / w) =
      Real.log τD + Real.log a + τC / (τC - τD) * Real.log β - Real.log w := by
    rw [Real.log_div (by positivity) hw.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul hτD.ne' ha.ne', Real.log_rpow hβ]
  have hk : (τC - τD) / τD * (τC / (τC - τD) - 1) = 1 := by
    field_simp
    ring
  have hlogx : Real.log xbar = (τC - τD) / τD * (w - τD) + Real.log β := by
    rw [hxbar, stagHuntFrequency, Real.log_rpow hB, hlogB]
    have : Real.log τD + Real.log a - Real.log w = w - τD - Real.log β := by linarith
    linear_combination ((τC - τD) / τD) * this + Real.log β * hk
  have hlamx : growthRate a 0 (β * a) (β * a) τC τD xbar = w / τD - 1 := by
    rw [hlam xbar hxpos, hlogx]
    field_simp
    ring
  have hFx : stationaryFunction a 0 (β * a) (β * a) τC τD xbar = 0 := by
    rw [hF xbar hxpos, hlamx]
    have h1 : -((w / τD - 1) * τD) = τD + -w := by field_simp; ring
    have h2 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
    have hinv : τD * τD⁻¹ = 1 := mul_inv_cancel₀ hτD.ne'
    rw [h1, Real.exp_add]
    linear_combination (Real.exp (-w) / τD) * hwz' + (-(w / τD)) * h2 +
      (β * a * Real.exp τD * Real.exp (-w)) * hinv
  -- `μ ↦ μ + 1 - β a e^{-μ τ_D}` is strictly increasing, so `F` has one positive zero.
  have hg : StrictMono fun μ : ℝ => μ + 1 - β * a * Real.exp (-(μ * τD)) := by
    intro μ₁ μ₂ h
    have hE : Real.exp (-(μ₂ * τD)) ≤ Real.exp (-(μ₁ * τD)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hβa : 0 < β * a := by positivity
    simp only
    nlinarith
  have hunique : ∀ y, 0 < y → stationaryFunction a 0 (β * a) (β * a) τC τD y = 0 → y = xbar := by
    intro y hy hFy
    have h1 := (hF y hy).1 hFy
    have h2 := (hF xbar hxpos).1 hFx
    have heq : growthRate a 0 (β * a) (β * a) τC τD y =
        growthRate a 0 (β * a) (β * a) τC τD xbar :=
      hg.injective (h1.trans h2.symm)
    rw [hlam y hy, hlam xbar hxpos] at heq
    have hlog : Real.log y = Real.log xbar := by
      have := mul_left_cancel₀ (one_div_ne_zero hs) heq
      linarith
    exact Real.log_injOn_pos (mem_Ioi.2 hy) (mem_Ioi.2 hxpos) hlog
  exact ⟨hxpos, hFx, hunique, fun hlt =>
    (isStationaryFrequency_iff hτC hτD.le hτ ⟨hxpos, hlt⟩ (hCp xbar hxpos) (hDp xbar)).2 hFx⟩

/-- **Stag-hunt stationary frequency through the principal Lambert branch.** Consider the stag hunt
with payoffs `a, 0` to `C` and `β a, β a` to `D`, where `a > 0` and `β > 0`, and delays `τ_C ≥ 0`
and `τ_D > 0` with `τ_C ≠ τ_D`. Let `W_p` be the principal branch of the Lambert function
(`lambertW`) and `x̄ = (τ_D a β^{τ_C / (τ_C - τ_D)} / W_p(τ_D β a e^{τ_D}))^{(τ_C - τ_D) / τ_D}`.
Then `x̄ > 0`, `x̄` is a zero of the stationary-state function `F` (`stationaryFunction`), it is
the only positive zero of `F`, and when `x̄ < 1` it is a stationary frequency.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section III.A, equations (14) and
(17). -/
theorem stagHunt_stationaryFrequency (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτD : 0 < τD)
    (hτ : τC ≠ τD) :
    let xbar := stagHuntFrequency a β τC τD (lambertW (τD * β * a * Real.exp τD))
    0 < xbar ∧ stationaryFunction a 0 (β * a) (β * a) τC τD xbar = 0 ∧
      (∀ y, 0 < y → stationaryFunction a 0 (β * a) (β * a) τC τD y = 0 → y = xbar) ∧
      (xbar < 1 → IsStationaryFrequency a 0 (β * a) (β * a) τC τD xbar) := by
  have hz : -Real.exp (-1) ≤ τD * β * a * Real.exp τD := by
    have : 0 < τD * β * a * Real.exp τD := by positivity
    linarith [Real.exp_pos (-1)]
  exact stagHunt_of_mul_exp ha hβ hτC hτD hτ (lambertW_mul_exp hz)

/-- **A growing stag-hunt population at an interior stationary state needs `a > 1`.** In the stag
hunt with payoffs `a, 0` to `C` and `β a, β a` to `D`, where `a > 0` and `0 < β ≤ 1`, and delays
with `τ_D ≥ 0` and `τ_C ≠ τ_D`, let `x̄ > 0` be a zero of the stationary-state function `F`
(`stationaryFunction`; for `τ_C ≥ 0` and `x̄ < 1`, exactly an interior stationary frequency) with
positive growth rate `λ(x̄) > 0` (`growthRate`). Then `a β > 1`, and so `a > 1`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section III.A, the inequality (16)
and the case `τ_C < τ_D` after it. -/
theorem stagHunt_one_lt_of_growthRate_pos {xbar : ℝ} (ha : 0 < a) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hτD : 0 ≤ τD) (hτ : τC ≠ τD) (hx : 0 < xbar)
    (hF : stationaryFunction a 0 (β * a) (β * a) τC τD xbar = 0)
    (hlam : 0 < growthRate a 0 (β * a) (β * a) τC τD xbar) : 1 < a * β ∧ 1 < a := by
  rw [stationaryFunction_eq hτ (by rw [payoff_stagHunt_C]; positivity)
    (by rw [payoff_stagHunt_D]; positivity), payoff_stagHunt_D] at hF
  have hE : Real.exp (-(growthRate a 0 (β * a) (β * a) τC τD xbar * τD)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have hβa : 0 < β * a := by positivity
  have h1 : 1 < a * β := by nlinarith
  exact ⟨h1, by nlinarith⟩

end StagHunt

end Domains.Biology.Dynamics.StrategyDependentDelays
