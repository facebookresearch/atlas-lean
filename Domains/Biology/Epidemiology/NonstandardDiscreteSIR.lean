/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# A nonstandard discrete-time SIR model

The continuous SIR model with standard incidence, `x' = -b x y / (x + y)`,
`y' = b x y / (x + y) - c y`, `z' = c y`, with transmission rate `b > 0` and removal rate `c > 0`,
is discretized with step size `h > 0` by the Mickens-type nonstandard finite difference scheme of
Lemos-Silva, Vaz and Torres:

  `(x_{n+1} - x_n) / h = -b x_{n+1} y_n / (x_n + y_n)`,
  `(y_{n+1} - y_n) / h = b x_{n+1} y_n / (x_n + y_n) - c y_{n+1}`,
  `(z_{n+1} - z_n) / h = c y_{n+1}`.

The first two equations of the continuous model are those of
`Domains.Biology.Epidemiology.SIRNonConserving.IsSolution` with constant rates `λ = b` and
`γ = c`. In the scheme the new values enter each equation linearly: for `b, c, h > 0` and
`x_n, y_n > 0` they are `x_{n+1} = x_n (x_n + y_n) / (x_n + y_n (1 + b h))`, then `y_{n+1}` and
`z_{n+1}`, and `x_{n+1} / y_{n+1} = ξ x_n / y_n` with `ξ = (1 + c h) / (1 + b h)`.

## Main definitions

* `IsSolution b c h x y z`: the sequences `x`, `y`, `z` satisfy the scheme at every step.

## Main result

* `exact_solution_and_long_term`: let `b, c, h > 0`, `x₀, y₀ > 0`, `z₀ ≥ 0`,
  `N = x₀ + y₀ + z₀`, `κ = x₀ / y₀`, `ξ = (1 + c h) / (1 + b h)` and `R₀ = b / c`. The scheme has
  a solution with these initial values, and every such solution satisfies the explicit
  recursion, stays nonnegative with `x_n + y_n + z_n = N`, has
  `x_n = x₀ ∏_{i=1}^n (1 + κ ξ^{i-1}) / (1 + b h + κ ξ^{i-1})`,
  `y_n = (y₀ / ξ^n) ∏_{i=1}^n (1 + κ ξ^{i-1}) / (1 + b h + κ ξ^{i-1})` and
  `z_n = N - x_n - y_n`, converges to `(0, 0, N)` if `R₀ ≥ 1`, and converges to `(α, 0, N - α)`
  for some `α` with `0 < α ≤ N` if `R₀ < 1`.

## Proof sketch

Positivity of `x_n` and `y_n` and the explicit recursion follow together by induction, and adding
the three equations gives `x_n + y_n + z_n = N`. The ratio `x_n / y_n` is `κ ξ^n`, which turns the
recursion for `x` into the product formula. The removed class grows by `c h y_{n+1}` at each step
and is at most `N`, so `∑ y_n < ∞` and `y_n → 0`; `x_n` decreases, so it converges. If `b ≥ c`,
then `ξ ≤ 1` and the factor `(1 + κ ξ^n) / (1 + b h + κ ξ^n)` of step `n` is at most
`(1 + κ) / (1 + b h + κ) < 1`, so `x_n → 0`. If `b < c`, then `ξ > 1`, that factor is at least
`exp (-(b h / κ) ξ^{-n})`, and the geometric series bounds `x_n` below by a positive constant.

## References

* M. Lemos-Silva, S. Vaz and D. F. M. Torres, *Exact solution for a discrete-time SIR model*,
  Applied Numerical Mathematics 207 (2025), 339–347; preprint arXiv:2409.09157 (2024), Section 3:
  the scheme (5)–(7), Proposition 2, Theorem 1 and Theorems 2 and 3.
-/

@[expose] public section

open Filter Finset Topology

namespace Domains.Biology.Epidemiology.NonstandardDiscreteSIR

/-- **Nonstandard discrete-time SIR scheme.** The sequences `x`, `y`, `z : ℕ → ℝ` (susceptible,
infected and removed individuals at steps `n = 0, 1, 2, …`) satisfy, at every step `n`, the
Mickens-type nonstandard finite difference scheme for the SIR model with standard incidence, with
transmission rate `b`, removal rate `c` and step size `h`:
`(x (n + 1) - x n) / h = -(b x (n + 1) y n / (x n + y n))`,
`(y (n + 1) - y n) / h = b x (n + 1) y n / (x n + y n) - c y (n + 1)` and
`(z (n + 1) - z n) / h = c y (n + 1)`.
Divisions follow Lean's convention `a / 0 = 0`.

Source: M. Lemos-Silva, S. Vaz and D. F. M. Torres (2025), Section 3, system (5). -/
structure IsSolution (b c h : ℝ) (x y z : ℕ → ℝ) : Prop where
  /-- Susceptibles are infected at the nonlocal rate `b x (n + 1) y n / (x n + y n)`. -/
  susceptible (n : ℕ) : (x (n + 1) - x n) / h = -(b * x (n + 1) * y n / (x n + y n))
  /-- Infected individuals gain the new infections and are removed at rate `c y (n + 1)`. -/
  infected (n : ℕ) : (y (n + 1) - y n) / h = b * x (n + 1) * y n / (x n + y n) - c * y (n + 1)
  /-- Removed individuals accumulate at rate `c y (n + 1)`. -/
  removed (n : ℕ) : (z (n + 1) - z n) / h = c * y (n + 1)

variable {b c h : ℝ} {x y z : ℕ → ℝ}

/-! ### The explicit recursion -/

-- One step of the scheme from positive `x n` and `y n`, solved for the new values (system (7)).
private lemma IsSolution.step (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) {n : ℕ} (hx : 0 < x n) (hy : 0 < y n) :
    x (n + 1) = x n * (x n + y n) / (x n + y n * (1 + b * h)) ∧
      y (n + 1) = y n * (1 + b * h) * (x n + y n) / ((1 + c * h) * (x n + y n * (1 + b * h))) ∧
      z (n + 1) = c * h * y n * (1 + b * h) * (x n + y n) /
        ((1 + c * h) * (x n + y n * (1 + b * h))) + z n := by
  have hS : 0 < x n + y n := add_pos hx hy
  have hD : 0 < x n + y n * (1 + b * h) := by positivity
  have hC : 0 < 1 + c * h := by positivity
  have e1 := hs.susceptible n
  have e2 := hs.infected n
  have e3 := hs.removed n
  rw [div_eq_iff hh.ne'] at e1 e2 e3
  have hx' : x (n + 1) = x n * (x n + y n) / (x n + y n * (1 + b * h)) := by
    rw [eq_div_iff hD.ne']
    field_simp at e1
    linear_combination e1
  have hy' : y (n + 1) =
      y n * (1 + b * h) * (x n + y n) / ((1 + c * h) * (x n + y n * (1 + b * h))) := by
    rw [eq_div_iff (mul_pos hC hD).ne']
    rw [hx'] at e2
    field_simp at e2
    linear_combination e2
  refine ⟨hx', hy', ?_⟩
  rw [show c * h * y n * (1 + b * h) * (x n + y n) / ((1 + c * h) * (x n + y n * (1 + b * h))) =
    c * h * (y n * (1 + b * h) * (x n + y n) / ((1 + c * h) * (x n + y n * (1 + b * h)))) by ring,
    ← hy']
  linear_combination e3

-- Every solution with `x 0, y 0 > 0` stays positive in `x` and `y`.
private lemma IsSolution.pos (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (n : ℕ) : 0 < x n ∧ 0 < y n := by
  induction n with
  | zero => exact ⟨hx₀, hy₀⟩
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    obtain ⟨h1, h2, -⟩ := hs.step hb hc hh hx hy
    rw [h1, h2]
    exact ⟨by positivity, by positivity⟩

-- Adding the three equations: the total `x n + y n + z n` is conserved.
private lemma IsSolution.total (hs : IsSolution b c h x y z) (hh : h ≠ 0) (n : ℕ) :
    x n + y n + z n = x 0 + y 0 + z 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (x (n + 1) - x n) / h + (y (n + 1) - y n) / h + (z (n + 1) - z n) / h = 0 := by
      rw [hs.susceptible n, hs.infected n, hs.removed n]
      ring
    rw [← add_div, ← add_div, div_eq_zero_iff] at e
    rcases e with e | e
    · linear_combination e + ih
    · exact absurd e hh

-- The ratio `x n / y n` is multiplied by `ξ = (1 + c h) / (1 + b h)` at each step.
private lemma IsSolution.ratio (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (n : ℕ) :
    x n / y n = x 0 / y 0 * ((1 + c * h) / (1 + b * h)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hx, hy⟩ := hs.pos hb hc hh hx₀ hy₀ n
    obtain ⟨h1, h2, -⟩ := hs.step hb hc hh hx hy
    have hS : 0 < x n + y n := add_pos hx hy
    have hD : 0 < x n + y n * (1 + b * h) := by positivity
    have hB : 0 < 1 + b * h := by positivity
    have hC : 0 < 1 + c * h := by positivity
    rw [h1, h2, pow_succ, ← mul_assoc, ← ih]
    field_simp

/-! ### The exact solution -/

-- The product formula for `x`, by induction from the explicit recursion and the ratio.
private lemma IsSolution.x_eq_prod (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (n : ℕ) :
    x n = x 0 * ∏ i ∈ Icc 1 n, (1 + x 0 / y 0 * ((1 + c * h) / (1 + b * h)) ^ (i - 1)) /
      (1 + b * h + x 0 / y 0 * ((1 + c * h) / (1 + b * h)) ^ (i - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, Nat.add_sub_cancel,
      ← hs.ratio hb hc hh hx₀ hy₀ n]
    obtain ⟨hx, hy⟩ := hs.pos hb hc hh hx₀ hy₀ n
    have hD : 0 < x n + y n * (1 + b * h) := by positivity
    rw [(hs.step hb hc hh hx hy).1]
    field_simp
    ring

-- The product formula for `y`, from that for `x` and the ratio.
private lemma IsSolution.y_eq_prod (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (n : ℕ) :
    y n = y 0 / ((1 + c * h) / (1 + b * h)) ^ n *
      ∏ i ∈ Icc 1 n, (1 + x 0 / y 0 * ((1 + c * h) / (1 + b * h)) ^ (i - 1)) /
        (1 + b * h + x 0 / y 0 * ((1 + c * h) / (1 + b * h)) ^ (i - 1)) := by
  have hr := hs.ratio hb hc hh hx₀ hy₀ n
  have hx := hs.x_eq_prod hb hc hh hx₀ hy₀ n
  obtain ⟨hxn, hyn⟩ := hs.pos hb hc hh hx₀ hy₀ n
  have hξ : 0 < ((1 + c * h) / (1 + b * h)) ^ n := by positivity
  generalize (∏ i ∈ Icc 1 n, (1 + x 0 / y 0 * ((1 + c * h) / (1 + b * h)) ^ (i - 1)) /
    (1 + b * h + x 0 / y 0 * ((1 + c * h) / (1 + b * h)) ^ (i - 1))) = P at hx ⊢
  generalize ((1 + c * h) / (1 + b * h)) ^ n = ξn at hr hξ ⊢
  rw [div_eq_iff hyn.ne', hx] at hr
  rw [div_mul_eq_mul_div, eq_div_iff hξ.ne']
  field_simp at hr
  linear_combination -hr

/-! ### Long-term behaviour -/

-- `x` decreases along every solution with positive initial values.
private lemma IsSolution.x_succ_le (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (n : ℕ) : x (n + 1) ≤ x n := by
  obtain ⟨hx, hy⟩ := hs.pos hb hc hh hx₀ hy₀ n
  have hD : 0 < x n + y n * (1 + b * h) := by positivity
  rw [(hs.step hb hc hh hx hy).1, div_le_iff₀ hD]
  nlinarith [mul_pos (mul_pos hx hy) (mul_pos hb hh)]

-- The removed class grows by `c h y (n + 1)` at each step.
private lemma IsSolution.z_succ (hs : IsSolution b c h x y z) (hh : h ≠ 0) (n : ℕ) :
    z (n + 1) = z n + c * h * y (n + 1) := by
  have e := hs.removed n
  rw [div_eq_iff hh] at e
  linear_combination e

-- `y n → 0`: the removed class is bounded by the total, so `∑ y n` converges.
private lemma IsSolution.tendsto_y (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (hz₀ : 0 ≤ z 0) :
    Tendsto y atTop (𝓝 0) := by
  have hsum : ∀ n, ∑ k ∈ range n, y (k + 1) ≤ (x 0 + y 0 + z 0) / (c * h) := by
    intro n
    have hz : ∑ k ∈ range n, c * h * y (k + 1) = z n - z 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, hs.z_succ hh.ne' n]; ring
    rw [← mul_sum] at hz
    obtain ⟨hx, hy⟩ := hs.pos hb hc hh hx₀ hy₀ n
    rw [le_div_iff₀ (mul_pos hc hh), mul_comm]
    linarith [hs.total hh.ne' n]
  have hsm : Summable fun k => y (k + 1) :=
    summable_of_sum_range_le (fun k => (hs.pos hb hc hh hx₀ hy₀ (k + 1)).2.le) hsum
  exact (tendsto_add_atTop_iff_nat 1).mp hsm.tendsto_atTop_zero

-- If `b ≥ c`, then `x n → 0`: each step multiplies `x` by at most `(1 + κ) / (1 + b h + κ) < 1`.
private lemma IsSolution.tendsto_x_zero (hs : IsSolution b c h x y z) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (hcb : c ≤ b) : Tendsto x atTop (𝓝 0) := by
  set κ := x 0 / y 0 with hκ
  have hκ0 : 0 < κ := div_pos hx₀ hy₀
  set q := (1 + κ) / (1 + b * h + κ) with hq
  have hbh : 0 < b * h := mul_pos hb hh
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hle : ∀ n, x n ≤ x 0 * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hx, hy⟩ := hs.pos hb hc hh hx₀ hy₀ n
      have hξ1 : ((1 + c * h) / (1 + b * h)) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))
      have hκn : x n ≤ κ * y n := by
        have h1 : x n / y n ≤ κ := by
          rw [hs.ratio hb hc hh hx₀ hy₀ n]
          exact mul_le_of_le_one_right hκ0.le hξ1
        rwa [div_le_iff₀ hy] at h1
      have hD : 0 < x n + y n * (1 + b * h) := by positivity
      have hfac : (x n + y n) / (x n + y n * (1 + b * h)) ≤ q := by
        rw [hq, div_le_div_iff₀ hD (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hκn hbh.le]
      rw [(hs.step hb hc hh hx hy).1, pow_succ, ← mul_assoc, mul_div_assoc]
      calc x n * ((x n + y n) / (x n + y n * (1 + b * h))) ≤ x n * q :=
            mul_le_mul_of_nonneg_left hfac hx.le
        _ ≤ x 0 * q ^ n * q := mul_le_mul_of_nonneg_right ih hq0
  have hlim : Tendsto (fun n => x 0 * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (x 0)
  exact squeeze_zero (fun n => (hs.pos hb hc hh hx₀ hy₀ n).1.le) hle hlim

-- If `b < c`, then `x` stays above a positive constant: the factor of step `n` is at least
-- `exp (-(b h / κ) r ^ n)` with `r = (1 + b h) / (1 + c h) < 1`.
private lemma IsSolution.exists_lower_bound (hs : IsSolution b c h x y z) (hb : 0 < b)
    (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x 0) (hy₀ : 0 < y 0) (hbc : b < c) :
    ∃ L, 0 < L ∧ ∀ n, L ≤ x n := by
  set κ := x 0 / y 0 with hκ
  have hκ0 : 0 < κ := div_pos hx₀ hy₀
  set r := (1 + b * h) / (1 + c * h) with hr
  have hbh : 0 < b * h := mul_pos hb hh
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    nlinarith
  have key : ∀ n, x 0 * Real.exp (-(b * h / κ * ∑ i ∈ range n, r ^ i)) ≤ x n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hx, hy⟩ := hs.pos hb hc hh hx₀ hy₀ n
      have hyx : y n / x n = r ^ n / κ := by
        have h1 := hs.ratio hb hc hh hx₀ hy₀ n
        have hB : 0 < 1 + b * h := by positivity
        have hC : 0 < 1 + c * h := by positivity
        rw [hr, div_pow, hκ]
        rw [div_pow] at h1
        field_simp at h1 ⊢
        linear_combination -h1
      have ht : b * h * y n / (x n + y n) ≤ b * h / κ * r ^ n := by
        calc b * h * y n / (x n + y n) ≤ b * h * y n / x n :=
              div_le_div_of_nonneg_left (by positivity) hx (by linarith)
          _ = b * h * (y n / x n) := by ring
          _ = b * h / κ * r ^ n := by rw [hyx]; ring
      have hD : 0 < x n + y n * (1 + b * h) := by positivity
      have hf : Real.exp (-(b * h / κ * r ^ n)) ≤ (x n + y n) / (x n + y n * (1 + b * h)) := by
        have h1 : Real.exp (-(b * h / κ * r ^ n)) ≤ Real.exp (-(b * h * y n / (x n + y n))) :=
          Real.exp_le_exp.mpr (neg_le_neg ht)
        have h2 : (x n + y n) / (x n + y n * (1 + b * h)) =
            (b * h * y n / (x n + y n) + 1)⁻¹ := by
          field_simp
          ring
        have h3 : Real.exp (-(b * h * y n / (x n + y n))) ≤ (b * h * y n / (x n + y n) + 1)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
        rw [h2]
        exact h1.trans h3
      rw [(hs.step hb hc hh hx hy).1, sum_range_succ, mul_add, neg_add, Real.exp_add]
      calc x 0 * (Real.exp (-(b * h / κ * ∑ i ∈ range n, r ^ i)) *
            Real.exp (-(b * h / κ * r ^ n)))
          = x 0 * Real.exp (-(b * h / κ * ∑ i ∈ range n, r ^ i)) *
            Real.exp (-(b * h / κ * r ^ n)) := by ring
        _ ≤ x n * Real.exp (-(b * h / κ * r ^ n)) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ ≤ x n * ((x n + y n) / (x n + y n * (1 + b * h))) :=
            mul_le_mul_of_nonneg_left hf hx.le
        _ = x n * (x n + y n) / (x n + y n * (1 + b * h)) := by ring
  refine ⟨x 0 * Real.exp (-(b * h / κ * (1 - r)⁻¹)), by positivity, fun n => le_trans ?_ (key n)⟩
  have hgeom : ∑ i ∈ range n, r ^ i ≤ (1 - r)⁻¹ := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0.le hr1
    rwa [← Finset.range_eq_Ico, pow_zero, one_div] at h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left hgeom (by positivity)))) hx₀.le

/-! ### Existence -/

-- The orbit of the explicit recursion (system (7)) from `(x₀, y₀, z₀)`.
private noncomputable def orbit (b c h x₀ y₀ z₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x₀, y₀, z₀)
  | n + 1 =>
    let p := orbit b c h x₀ y₀ z₀ n
    (p.1 * (p.1 + p.2.1) / (p.1 + p.2.1 * (1 + b * h)),
      p.2.1 * (1 + b * h) * (p.1 + p.2.1) / ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))),
      c * h * p.2.1 * (1 + b * h) * (p.1 + p.2.1) / ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))) +
        p.2.2)

private lemma orbit_pos (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) {x₀ y₀ z₀ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y₀) (n : ℕ) :
    0 < (orbit b c h x₀ y₀ z₀ n).1 ∧ 0 < (orbit b c h x₀ y₀ z₀ n).2.1 := by
  induction n with
  | zero => exact ⟨hx₀, hy₀⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [orbit]
    exact ⟨by positivity, by positivity⟩

-- The orbit solves the scheme.
private lemma isSolution_orbit (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) {x₀ y₀ z₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    IsSolution b c h (fun n => (orbit b c h x₀ y₀ z₀ n).1) (fun n => (orbit b c h x₀ y₀ z₀ n).2.1)
      (fun n => (orbit b c h x₀ y₀ z₀ n).2.2) where
  susceptible n := by
    obtain ⟨h1, h2⟩ := orbit_pos (z₀ := z₀) hb hc hh hx₀ hy₀ n
    have hD : 0 < (orbit b c h x₀ y₀ z₀ n).1 + (orbit b c h x₀ y₀ z₀ n).2.1 * (1 + b * h) := by
      positivity
    simp only [orbit]
    field_simp
    ring
  infected n := by
    obtain ⟨h1, h2⟩ := orbit_pos (z₀ := z₀) hb hc hh hx₀ hy₀ n
    have hD : 0 < (orbit b c h x₀ y₀ z₀ n).1 + (orbit b c h x₀ y₀ z₀ n).2.1 * (1 + b * h) := by
      positivity
    have hC : 0 < 1 + c * h := by positivity
    simp only [orbit]
    field_simp
    ring
  removed n := by
    obtain ⟨h1, h2⟩ := orbit_pos (z₀ := z₀) hb hc hh hx₀ hy₀ n
    have hD : 0 < (orbit b c h x₀ y₀ z₀ n).1 + (orbit b c h x₀ y₀ z₀ n).2.1 * (1 + b * h) := by
      positivity
    have hC : 0 < 1 + c * h := by positivity
    simp only [orbit]
    field_simp
    ring

/-! ### The main theorem -/

/-- **Exact solution and long-term behaviour of the nonstandard discrete-time SIR model.** Let
`b > 0`, `c > 0`, `h > 0`, `x₀ > 0`, `y₀ > 0` and `z₀ ≥ 0`, and write `N = x₀ + y₀ + z₀`,
`κ = x₀ / y₀`, `ξ = (1 + c h) / (1 + b h)` and `R₀ = b / c`. The scheme `IsSolution b c h` with
transmission rate `b`, removal rate `c` and step size `h` has a solution `(x, y, z)` with
`x 0 = x₀`, `y 0 = y₀` and `z 0 = z₀`, and every such solution satisfies:

* (explicit recursion) for all `n`, `x (n + 1) = x n (x n + y n) / (x n + y n (1 + b h))`,
  `y (n + 1) = y n (1 + b h) (x n + y n) / ((1 + c h) (x n + y n (1 + b h)))` and
  `z (n + 1) = c h y n (1 + b h) (x n + y n) / ((1 + c h) (x n + y n (1 + b h))) + z n`;
* (dynamical consistency) for all `n`, `x n ≥ 0`, `y n ≥ 0`, `z n ≥ 0` and
  `x n + y n + z n = N`;
* (exact solution) for all `n`,
  `x n = x₀ ∏_{i=1}^n (1 + κ ξ^(i-1)) / (1 + b h + κ ξ^(i-1))`,
  `y n = (y₀ / ξ^n) ∏_{i=1}^n (1 + κ ξ^(i-1)) / (1 + b h + κ ξ^(i-1))` and `z n = N - x n - y n`;
* (long-term behaviour) if `R₀ ≥ 1`, then `(x n, y n, z n) → (0, 0, N)` as `n → ∞`; if `R₀ < 1`,
  then `(x n, y n, z n) → (α, 0, N - α)` for some `α` with `0 < α ≤ N`.

Source: M. Lemos-Silva, S. Vaz and D. F. M. Torres (2025), Section 3: the scheme (5)–(6) and its
explicit form (7), Proposition 2 (nonnegativity and `x n + y n + z n = N`), Theorem 1 (the
product formula, with `z n = N - x n - y n`), and Theorems 2 and 3 (the limits), where
`R₀ = b / c` (Section 3.4). -/
theorem exact_solution_and_long_term {b c h x₀ y₀ z₀ N κ ξ R₀ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀) (hN : N = x₀ + y₀ + z₀)
    (hκ : κ = x₀ / y₀) (hξ : ξ = (1 + c * h) / (1 + b * h)) (hR₀ : R₀ = b / c) :
    (∃ x y z : ℕ → ℝ, IsSolution b c h x y z ∧ x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀) ∧
    ∀ x y z : ℕ → ℝ, IsSolution b c h x y z → x 0 = x₀ → y 0 = y₀ → z 0 = z₀ →
      (∀ n, x (n + 1) = x n * (x n + y n) / (x n + y n * (1 + b * h)) ∧
        y (n + 1) = y n * (1 + b * h) * (x n + y n) / ((1 + c * h) * (x n + y n * (1 + b * h))) ∧
        z (n + 1) = c * h * y n * (1 + b * h) * (x n + y n) /
          ((1 + c * h) * (x n + y n * (1 + b * h))) + z n) ∧
      (∀ n, 0 ≤ x n ∧ 0 ≤ y n ∧ 0 ≤ z n ∧ x n + y n + z n = N) ∧
      (∀ n, x n = x₀ * ∏ i ∈ Icc 1 n, (1 + κ * ξ ^ (i - 1)) / (1 + b * h + κ * ξ ^ (i - 1)) ∧
        y n = y₀ / ξ ^ n * ∏ i ∈ Icc 1 n, (1 + κ * ξ ^ (i - 1)) / (1 + b * h + κ * ξ ^ (i - 1)) ∧
        z n = N - x n - y n) ∧
      (1 ≤ R₀ → Tendsto (fun n => (x n, y n, z n)) atTop (𝓝 (0, 0, N))) ∧
      (R₀ < 1 → ∃ α ∈ Set.Ioc 0 N,
        Tendsto (fun n => (x n, y n, z n)) atTop (𝓝 (α, 0, N - α))) := by
  refine ⟨⟨fun n => (orbit b c h x₀ y₀ z₀ n).1, fun n => (orbit b c h x₀ y₀ z₀ n).2.1,
    fun n => (orbit b c h x₀ y₀ z₀ n).2.2, isSolution_orbit hb hc hh hx₀ hy₀, rfl, rfl, rfl⟩, ?_⟩
  intro x y z hs hx0 hy0 hz0
  subst hx0 hy0 hz0 hN hκ hξ hR₀
  have hpos := hs.pos hb hc hh hx₀ hy₀
  have htot := hs.total hh.ne'
  have hzn : ∀ n, 0 ≤ z n := by
    intro n
    induction n with
    | zero => exact hz₀
    | succ n ih =>
      rw [hs.z_succ hh.ne' n]
      have := (hpos (n + 1)).2
      positivity
  have hz : ∀ n, z n = x 0 + y 0 + z 0 - x n - y n := fun n => by linarith [htot n]
  have hzlim : ∀ α, Tendsto x atTop (𝓝 α) →
      Tendsto z atTop (𝓝 (x 0 + y 0 + z 0 - α)) := by
    intro α hα
    have := (tendsto_const_nhds (x := x 0 + y 0 + z 0)).sub hα |>.sub
      (hs.tendsto_y hb hc hh hx₀ hy₀ hz₀)
    rw [sub_zero] at this
    exact this.congr fun n => (hz n).symm
  refine ⟨fun n => hs.step hb hc hh (hpos n).1 (hpos n).2,
    fun n => ⟨(hpos n).1.le, (hpos n).2.le, hzn n, htot n⟩,
    fun n => ⟨hs.x_eq_prod hb hc hh hx₀ hy₀ n, hs.y_eq_prod hb hc hh hx₀ hy₀ n, hz n⟩,
    fun hR => ?_, fun hR => ?_⟩
  · have hcb : c ≤ b := (one_le_div hc).1 hR
    have hx := hs.tendsto_x_zero hb hc hh hx₀ hy₀ hcb
    have hzl := hzlim 0 hx
    rw [sub_zero] at hzl
    exact hx.prodMk_nhds ((hs.tendsto_y hb hc hh hx₀ hy₀ hz₀).prodMk_nhds hzl)
  · have hbc : b < c := (div_lt_one hc).1 hR
    have hanti : Antitone x := antitone_nat_of_succ_le (hs.x_succ_le hb hc hh hx₀ hy₀)
    have hbdd : BddBelow (Set.range x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hpos n).1.le⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    obtain ⟨L, hL, hLx⟩ := hs.exists_lower_bound hb hc hh hx₀ hy₀ hbc
    refine ⟨⨅ n, x n, ⟨hL.trans_le (le_ciInf hLx), ?_⟩,
      hlim.prodMk_nhds ((hs.tendsto_y hb hc hh hx₀ hy₀ hz₀).prodMk_nhds (hzlim _ hlim))⟩
    exact (ciInf_le hbdd 0).trans (by linarith)

end Domains.Biology.Epidemiology.NonstandardDiscreteSIR
