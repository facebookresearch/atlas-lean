/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NonstandardDiscreteSIR

/-! Tests for the nonstandard discrete-time SIR scheme: an explicit solution for `b = c`, to which
`exact_solution_and_long_term` applies at the boundary `R₀ = 1`, and non-vacuity witnesses for
`exact_solution_and_long_term` with `R₀ = 2` and `R₀ = 1 / 2`, whose first iterates are computed
exactly from the explicit recursion and compared with the product formula. -/

open Filter Topology

namespace DomainsTest.Biology.Epidemiology.NonstandardDiscreteSIR

open Domains.Biology.Epidemiology.NonstandardDiscreteSIR

-- With `b = c = h = 1`, the sequences `x n = y n = (2 / 3) ^ n` and `z n = 2 - 2 (2 / 3) ^ n`
-- solve the scheme: from `x₀ = y₀ = 1` and `z₀ = 0`, each step multiplies `x` and `y` by
-- `(1 + κ) / (1 + b h + κ) = 2 / 3`, as `κ = 1` and `ξ = 1`.
private theorem isSolution_twoThirds :
    IsSolution 1 1 1 (fun n => (2 / 3 : ℝ) ^ n) (fun n => (2 / 3 : ℝ) ^ n)
      (fun n => 2 - 2 * (2 / 3 : ℝ) ^ n) where
  susceptible n := by
    have := pow_pos (by norm_num : (0 : ℝ) < 2 / 3) n
    field_simp
    ring
  infected n := by
    have := pow_pos (by norm_num : (0 : ℝ) < 2 / 3) n
    field_simp
    ring
  removed n := by
    ring

/-- With `b = c = h = 1`, the sequences `x n = y n = (2 / 3) ^ n` and `z n = 2 - 2 (2 / 3) ^ n`
solve the scheme. -/
example : IsSolution 1 1 1 (fun n => (2 / 3 : ℝ) ^ n) (fun n => (2 / 3 : ℝ) ^ n)
    (fun n => 2 - 2 * (2 / 3 : ℝ) ^ n) :=
  isSolution_twoThirds

/-- At the boundary `R₀ = 1` (`b = c = h = 1`), the explicit solution above converges to
`(0, 0, N)` with `N = 2`, as the long-term clause for `R₀ ≥ 1` says. -/
example : Tendsto (fun n => ((2 / 3 : ℝ) ^ n, (2 / 3 : ℝ) ^ n, 2 - 2 * (2 / 3 : ℝ) ^ n)) atTop
    (𝓝 (0, 0, 2)) :=
  ((exact_solution_and_long_term (N := 2) (κ := 1) (ξ := 1) (R₀ := 1) one_pos one_pos one_pos
    one_pos one_pos le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 _ _ _
    isSolution_twoThirds (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 le_rfl

/-- **Non-vacuity witness for `R₀ ≥ 1`.** With `b = 2`, `c = 1`, `h = 1`, `x₀ = 3`, `y₀ = 1`
and `z₀ = 0` (so `N = 4`, `κ = 3`, `ξ = 2 / 3` and `R₀ = 2`), a solution exists; the explicit
recursion gives `(x 1, y 1, z 1) = (2, 1, 1)` and `(x 2, y 2, z 2) = (6 / 5, 9 / 10, 19 / 10)`;
the product formula, evaluated on its own, gives the same `x 1`, `y 1`, `x 2` and `y 2`; and the
solution converges to `(0, 0, 4)`. -/
example : ∃ x y z : ℕ → ℝ, IsSolution 2 1 1 x y z ∧ x 0 = 3 ∧ y 0 = 1 ∧ z 0 = 0 ∧
    (x 1, y 1, z 1) = (2, 1, 1) ∧ (x 2, y 2, z 2) = (6 / 5, 9 / 10, 19 / 10) ∧
    3 * ∏ i ∈ Finset.Icc 1 1,
        (1 + 3 * (2 / 3 : ℝ) ^ (i - 1)) / (1 + 2 * 1 + 3 * (2 / 3) ^ (i - 1)) = 2 ∧
    1 / (2 / 3) ^ 1 * ∏ i ∈ Finset.Icc 1 1,
        (1 + 3 * (2 / 3 : ℝ) ^ (i - 1)) / (1 + 2 * 1 + 3 * (2 / 3) ^ (i - 1)) = 1 ∧
    3 * ∏ i ∈ Finset.Icc 1 2,
        (1 + 3 * (2 / 3 : ℝ) ^ (i - 1)) / (1 + 2 * 1 + 3 * (2 / 3) ^ (i - 1)) = 6 / 5 ∧
    1 / (2 / 3) ^ 2 * ∏ i ∈ Finset.Icc 1 2,
        (1 + 3 * (2 / 3 : ℝ) ^ (i - 1)) / (1 + 2 * 1 + 3 * (2 / 3) ^ (i - 1)) = 9 / 10 ∧
    Tendsto (fun n => (x n, y n, z n)) atTop (𝓝 (0, 0, 4)) := by
  obtain ⟨⟨x, y, z, hs, hx, hy, hz⟩, hall⟩ := exact_solution_and_long_term (b := 2) (c := 1)
    (h := 1) (x₀ := 3) (y₀ := 1) (z₀ := 0) (N := 4) (κ := 3) (ξ := 2 / 3) (R₀ := 2)
    (by norm_num) one_pos one_pos (by norm_num) one_pos le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hrec, -, -, hlim, -⟩ := hall x y z hs hx hy hz
  have h1 := hrec 0
  rw [hx, hy, hz] at h1
  norm_num at h1
  obtain ⟨hx1, hy1, hz1⟩ := h1
  have h2 := hrec 1
  rw [hx1, hy1, hz1] at h2
  norm_num at h2
  obtain ⟨hx2, hy2, hz2⟩ := h2
  refine ⟨x, y, z, hs, hx, hy, hz, by rw [hx1, hy1, hz1], by rw [hx2, hy2, hz2], ?_, ?_, ?_, ?_,
    hlim (by norm_num)⟩
  · norm_num
  · norm_num
  · rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.prod_pair (by norm_num)]
    norm_num
  · rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.prod_pair (by norm_num)]
    norm_num

/-- **Non-vacuity witness for `R₀ < 1`.** With `b = 1`, `c = 2`, `h = 1`, `x₀ = y₀ = 1` and
`z₀ = 0` (so `N = 2`, `κ = 1`, `ξ = 3 / 2` and `R₀ = 1 / 2`), a solution exists; the explicit
recursion gives `(x 1, y 1, z 1) = (2 / 3, 4 / 9, 8 / 9)`; the product formula, evaluated on its
own, gives the same `x 1` and `y 1`; and the solution converges to `(α, 0, 2 - α)` for some
`α` with `0 < α ≤ 2`. -/
example : ∃ x y z : ℕ → ℝ, IsSolution 1 2 1 x y z ∧ x 0 = 1 ∧ y 0 = 1 ∧ z 0 = 0 ∧
    (x 1, y 1, z 1) = (2 / 3, 4 / 9, 8 / 9) ∧
    1 * ∏ i ∈ Finset.Icc 1 1,
        (1 + 1 * (3 / 2 : ℝ) ^ (i - 1)) / (1 + 1 * 1 + 1 * (3 / 2) ^ (i - 1)) = 2 / 3 ∧
    1 / (3 / 2) ^ 1 * ∏ i ∈ Finset.Icc 1 1,
        (1 + 1 * (3 / 2 : ℝ) ^ (i - 1)) / (1 + 1 * 1 + 1 * (3 / 2) ^ (i - 1)) = 4 / 9 ∧
    ∃ α ∈ Set.Ioc (0 : ℝ) 2, Tendsto (fun n => (x n, y n, z n)) atTop (𝓝 (α, 0, 2 - α)) := by
  obtain ⟨⟨x, y, z, hs, hx, hy, hz⟩, hall⟩ := exact_solution_and_long_term (b := 1) (c := 2)
    (h := 1) (x₀ := 1) (y₀ := 1) (z₀ := 0) (N := 2) (κ := 1) (ξ := 3 / 2) (R₀ := 1 / 2)
    one_pos (by norm_num) one_pos one_pos one_pos le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hrec, -, -, -, hlim⟩ := hall x y z hs hx hy hz
  have h1 := hrec 0
  rw [hx, hy, hz] at h1
  norm_num at h1
  obtain ⟨hx1, hy1, hz1⟩ := h1
  exact ⟨x, y, z, hs, hx, hy, hz, by rw [hx1, hy1, hz1], by norm_num, by norm_num,
    hlim (by norm_num)⟩

end DomainsTest.Biology.Epidemiology.NonstandardDiscreteSIR
