/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bellman costs for inventory models

Definitions and evaluation laws for an immediate-replenishment inventory model with signed
stock, backlogging, and a fixed charge for positive orders. The post-order level is the action.
-/

@[expose] public noncomputable section

namespace Domains.OperationsResearch.Inventory

open MeasureTheory Set

/-- Given a post-order cost `f`, charge `K` exactly when `y > x`. The admissible actions are
`y ≥ x`; the value of this expression at inadmissible actions is not used. -/
def adjustedActionCost (K : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x < y then K + f y else f x

/-- Raising stock strictly above its current level incurs the setup charge. -/
lemma adjustedActionCost_of_lt (K : ℝ) (f : ℝ → ℝ) {x y : ℝ} (hxy : x < y) :
    adjustedActionCost K f x y = K + f y := ite_eq_left hxy

/-- The smaller of the no-order cost `f x` and the real `sInf` of the costs `K + f y` for
`y > x`. The `sInf` is `0` if those costs are not bounded below; this formula by itself
asserts neither a lower bound nor attainment. -/
def adjustedValue (K : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  min (f x) (sInf ((fun y ↦ K + f y) '' Ioi x))

/-- Order up to `S` if `x < s`; otherwise keep the current stock level `x`. -/
def orderUpTo (s S x : ℝ) : ℝ := if x < s then S else x

/-- Below the reorder point `s`, the policy selects the order-up-to level `S`. -/
lemma orderUpTo_of_lt {s x : ℝ} (S : ℝ) (hx : x < s) : orderUpTo s S x = S :=
  ite_eq_left hx

/-- At or above the reorder point `s`, the policy keeps the current stock `x`. -/
lemma orderUpTo_of_le {s x : ℝ} (S : ℝ) (hx : s ≤ x) : orderUpTo s S x = x :=
  ite_eq_right (not_lt_of_ge hx)

/-- Holding and backlog cost on signed stock `x`: a unit of negative stock costs `b`,
and a unit of positive stock costs `h`. -/
def periodCost (b h x : ℝ) : ℝ := b * max 0 (-x) + h * max 0 x

/-- With nonpositive signed stock, only the backlog term contributes. -/
lemma periodCost_of_nonpos (b h : ℝ) {x : ℝ} (hx : x ≤ 0) :
    periodCost b h x = b * (-x) := by
  simp [periodCost, max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]

/-- With nonnegative signed stock, only the holding term contributes. -/
lemma periodCost_of_nonneg (b h : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    periodCost b h x = h * x := by
  simp [periodCost, max_eq_left (neg_nonpos.mpr hx), max_eq_right hx]

/-- The Bochner integral of `w ↦ f (y - w)` against `μ`, where `y` is the post-order level.
For a probability measure and an integrable cost, this is the expected cost after demand.
Lean's Bochner integral equals `0` when the integrand is not integrable. -/
def expectedCost (μ : Measure ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ w, f (y - w) ∂μ

/-- Deterministic demand `w` evaluates the expected cost at the remaining stock `y - w`. -/
lemma expectedCost_dirac (w : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    expectedCost (Measure.dirac w) f y = f (y - w) :=
  integral_dirac _ _

/-- Cost at post-order stock `y` before subtracting the current-stock term or charging setup:
`c * y` plus the integrals, against `μ`, of the period and continuation costs after demand. -/
def postOrderCost (μ : Measure ℝ) (b h c : ℝ) (next : ℝ → ℝ) (y : ℝ) : ℝ :=
  c * y + expectedCost μ (periodCost b h) y + expectedCost μ next y

/-- The post-order cost combines `c * y` with the two cost integrals at level `y`. -/
lemma postOrderCost_eq (μ : Measure ℝ) (b h c : ℝ) (next : ℝ → ℝ) (y : ℝ) :
    postOrderCost μ b h c next y =
      c * y + expectedCost μ (periodCost b h) y + expectedCost μ next y := rfl

/-- Backward Bellman formula for `n` periods remaining, using the measure `μ` at each step.
At zero periods it is the terminal cost. For one more period at stock `x`, apply `adjustedValue`
to the post-order cost and subtract `c * x`. The formula is an attained minimum over levels
`y ≥ x` under the hypotheses of `finiteHorizon_optimalSS`, not for arbitrary inputs. -/
def value (μ : Measure ℝ) (b h K c : ℝ) (terminal : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => terminal
  | n + 1 => fun x ↦ adjustedValue K (postOrderCost μ b h c (value μ b h K c terminal n)) x - c * x

/-- With zero periods remaining, the value is the terminal cost function. -/
lemma value_zero (μ : Measure ℝ) (b h K c : ℝ) (terminal : ℝ → ℝ) :
    value μ b h K c terminal 0 = terminal := rfl

/-- For `n + 1` remaining periods, the value applies one Bellman step to the value with `n`
periods remaining. The subtraction of `c * x` converts post-order level to order quantity. -/
lemma value_succ (μ : Measure ℝ) (b h K c : ℝ) (terminal : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    value μ b h K c terminal (n + 1) x =
      adjustedValue K (postOrderCost μ b h c (value μ b h K c terminal n)) x - c * x := rfl

end Domains.OperationsResearch.Inventory
