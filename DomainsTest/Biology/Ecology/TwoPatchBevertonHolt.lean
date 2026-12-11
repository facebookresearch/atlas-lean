/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.TwoPatchBevertonHolt
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-patch Beverton–Holt model

For `r_A = 2`, `r_B = 3`, `K_A = 1` and `K_B = 2`:

* the source's form of the recruitment function and its fixed point `K`;
* one step at `δ = 1/2` from `(1, 1)` gives `(5/4, 5/4)`;
* at `δ = 0` the fixed point with positive coordinates is `(K_A, K_B) = (1, 2)`;
* at `δ = 1/2` the orbit from `(1, 0)`, on an axis, converges to the positive fixed point;
* at `δ = 1` the orbit from `(K_A, 0) = (1, 0)` goes to `(0, 1)` and then to `(3/2, 0)`, not back
  to `(1, 0)`, as `K_A ≠ K_B`;
* for `K_A = K_B = 1`, `(1, 1)` is fixed for every `δ` and is the positive fixed point.
-/

namespace DomainsTest.Biology.Ecology.TwoPatchBevertonHolt

open Filter Topology Set
open Domains.Biology.Ecology.TwoPatchBevertonHolt
open Domains.Biology.Ecology.BevertonHoltCushingHenson (bevertonHolt)

private noncomputable def p₀ : Params :=
  ⟨2, 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- The source's form `r N / (1 + ξ N)`: with `r = 3`, `K = 2` and `N = 1`, both sides are `3/2`.
example : bevertonHolt 3 2 1 = 3 * 1 / (1 + (3 - 1) / 2 * 1) := bevertonHolt_eq_div (by norm_num) 1

example : bevertonHolt 3 2 1 = 3 / 2 := by
  norm_num [bevertonHolt]

-- `K = 2` is the positive fixed point, and `N = 1` is not one.
example : bevertonHolt 3 2 2 = 2 :=
  (bevertonHolt_eq_self_iff (by norm_num) (by norm_num) (by norm_num)).2 rfl

example : bevertonHolt 3 2 1 ≠ 1 := fun h =>
  absurd ((bevertonHolt_eq_self_iff (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)

-- Perfect mixing: `f_A(1) = 1` and `f_B(1) = 3/2`, so both patches hold `5/4`.
example : step p₀ (1 / 2) (1, 1) = (5 / 4, 5 / 4) := by
  rw [(step_special p₀ (1, 1)).2.1]
  norm_num [p₀, bevertonHolt]

-- At `δ = 0` the positive fixed point is `(K_A, K_B)`.
example {x : ℝ × ℝ} (hx : 0 < x.1 ∧ 0 < x.2 ∧ step p₀ 0 x = x) : x = (1, 2) := by
  have hfix : step p₀ 0 (1, 2) = (1, 2) := by
    rw [(step_special p₀ (1, 2)).1]
    norm_num [p₀, bevertonHolt]
  exact (existsUnique_fixedPoint p₀ (by norm_num)).unique hx
    ⟨by norm_num, by norm_num, hfix⟩

-- At `δ = 1/2` the orbit from `(1, 0)` converges to the positive fixed point.
example : ∃ x : ℝ × ℝ, 0 < x.1 ∧ 0 < x.2 ∧ step p₀ (1 / 2) x = x ∧
    Tendsto (fun t => (step p₀ (1 / 2))^[t] (1, 0)) atTop (𝓝 x) := by
  obtain ⟨x, hx, -⟩ := existsUnique_fixedPoint p₀ (δ := 1 / 2) (by norm_num)
  exact ⟨x, hx.1, hx.2.1, hx.2.2, (tendsto_fixedPoint p₀ (by norm_num) hx).2 (by norm_num)
    (1, 0) (by norm_num) (by norm_num) (by simp)⟩

-- At `δ = 1` the orbit from `(K_A, 0) = (1, 0)` is `(1, 0)`, `(0, 1)`, `(3/2, 0)`, …: it does
-- not alternate between `(K_A, 0)` and `(0, K_A)`, as `K_A ≠ K_B`.
example : step p₀ 1 (1, 0) = (0, 1) := (endpoint_orbits p₀).2.2.1

example : step p₀ 1 (0, 1) = (3 / 2, 0) := by
  rw [(step_special p₀ (0, 1)).2.2]
  norm_num [p₀, bevertonHolt]

example : step p₀ 1 (0, 1) ≠ (1, 0) := fun h =>
  absurd ((endpoint_orbits p₀).2.2.2.1.1 h) (by norm_num [p₀])

-- Nor does that orbit converge to the positive fixed point.
example {x : ℝ × ℝ} (hx : 0 < x.2) :
    ¬Tendsto (fun t => (step p₀ 1)^[t] (1, 0)) atTop (𝓝 x) :=
  (endpoint_orbits p₀).2.2.2.2 1 (by simp) x hx

private noncomputable def p₁ : Params :=
  ⟨2, 3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- Equal capacities: `(1, 1)` is fixed for every `δ`, so it is the positive fixed point.
example (δ : ℝ) : step p₁ δ (1, 1) = (1, 1) := by
  have hA : bevertonHolt 2 1 1 = 1 := by norm_num [bevertonHolt]
  have hB : bevertonHolt 3 1 1 = 1 := by norm_num [bevertonHolt]
  simp only [step, p₁, hA, hB]
  ext <;> ring

example {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ}
    (hx : 0 < x.1 ∧ 0 < x.2 ∧ step p₁ δ x = x) : x.1 + x.2 = 2 := by
  have h := (fixedPoint_eq_of_capacity_eq p₁ rfl hδ hx).2
  simpa [p₁, one_add_one_eq_two] using h

end DomainsTest.Biology.Ecology.TwoPatchBevertonHolt
