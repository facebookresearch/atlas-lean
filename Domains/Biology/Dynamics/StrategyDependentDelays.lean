/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

## Main results

* `wellPosed`: for nonnegative payoffs and delays and a continuous history with
  `0 ≤ φ_x ≤ 1`, `φ_p ≥ 0` and `φ_p(0) > 0`, there is a solution, with `0 ≤ x ≤ 1` and `p > 0` for
  `t ≥ 0`, and every solution agrees with it on `[-τ_M, ∞)`.

## Implementation notes

The populations `(p_C, p_D) = (x p, (1 - x) p)` solve a delay differential equation whose
right-hand side, extended from the nonnegative quadrant by positive parts, is globally Lipschitz;
`MathlibExt.Analysis.ODE.DiscreteDelay` gives its well-posedness by the method of steps. Every
solution keeps `0 ≤ x ≤ 1` and `p > 0`, step by step, so it is a solution of that equation.

## References

* J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*,
  arXiv:2102.03823 (2021), Section II.A, equations (1) and (4)–(8) and Proposition 1.
-/

@[expose] public section

open Set Filter Function
open scoped Topology NNReal

namespace Domains.Biology.Dynamics.StrategyDependentDelays

open MathlibExt.Analysis.ODE.DiscreteDelay

/-- **Average payoff in a two-strategy game.** A strategy that earns `u` against `C` and `v`
against `D` has average payoff `u x + v (1 - x)` when `C` has frequency `x`: `payoff a b x` is
`U_C(x)` and `payoff c d x` is `U_D(x)`.

Source: J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.A, equation (1). -/
def payoff (u v x : ℝ) : ℝ := u * x + v * (1 - x)

/-- **Solution of the replicator dynamics with strategy-dependent time delays.** For payoffs
`a, b, c, d`, delays `τ_C, τ_D` and a history `(φ_x, φ_p)`, with `τ_M = max τ_C τ_D`,
`IsSolution a b c d τC τD φx φp x p` says that the frequency `x` of `C` and the population size
`p` satisfy: `x = φ_x` and `p = φ_p` on `[-τ_M, 0]`; `x` and `p` are continuous on `[-τ_M, ∞)`;
`p(t) ≠ 0` for `t ≥ 0`; and at every `t ≥ 0` the right derivatives are
`x'(t) = (x(t - τ_C) p(t - τ_C) U_C(x(t - τ_C)) (1 - x(t))`
`  - (1 - x(t - τ_D)) p(t - τ_D) U_D(x(t - τ_D)) x(t)) / p(t)` and
`p'(t) = -p(t) + x(t - τ_C) p(t - τ_C) U_C(x(t - τ_C)) + (1 - x(t - τ_D)) p(t - τ_D) U_D(x(t - τ_D))`,
with `U_C = payoff a b` and `U_D = payoff c d`. No sign is imposed on the history.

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

-- A step `h > 0` at most every positive delay.
private theorem exists_step (τC τD : ℝ) :
    ∃ h > 0, (τC ≤ 0 ∨ h ≤ τC) ∧ (τD ≤ 0 ∨ h ≤ τD) := by
  rcases le_or_gt τC 0 with hC | hC <;> rcases le_or_gt τD 0 with hD | hD
  · exact ⟨1, one_pos, Or.inl hC, Or.inl hD⟩
  · exact ⟨τD, hD, Or.inl hC, Or.inr le_rfl⟩
  · exact ⟨τC, hC, Or.inr le_rfl, Or.inl hD⟩
  · exact ⟨min τC τD, lt_min hC hD, Or.inr (min_le_left _ _), Or.inr (min_le_right _ _)⟩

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

/-- The populations `p_C = x p` and `p_D = (1 - x) p` of a solution solve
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

/-- **Solutions stay in the simplex.** For nonnegative payoffs and delays and a history with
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
  obtain ⟨k, hk, hkC, hkD⟩ := exists_step τC τD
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

/-- A solution with `0 ≤ x ≤ 1` and `p > 0` gives a solution `(x p, (1 - x) p)` of the population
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

/-- **Uniqueness.** For nonnegative payoffs and delays and a history with `0 ≤ φ_x ≤ 1` and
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

/-- **Existence.** For nonnegative payoffs and delays and a history continuous on `[-τ_M, 0]`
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
  obtain ⟨y, hyc, hy⟩ := exists_isDelaySolution hM (delays_mem hτC hτD) (continuous_popField a b c d)
    (lipschitzWith_popField a b c d) hψ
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

The condition `φ_p(0) > 0` cannot be dropped: the frequency equation divides by `p(0) = φ_p(0)`.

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

end Domains.Biology.Dynamics.StrategyDependentDelays
