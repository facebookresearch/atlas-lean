/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Kremser

/-!
# Tests of the Kremser equation

The two-stage absorber with unit flows (`A = 1`) checks the absorbed flow, the
coefficient bounds and the limit `2 / 3` at `A = 1`; entering solute `y (2 + 1) = 3`
forces the outlet composition `x 2 = 2` through the `A = 1` fraction `2 / 3`.
The one-stage absorber with `L = 2` (`A = 2`) checks the absorbed flow and the
coefficient bounds away from `A = 1`; entering solute `y (1 + 1) = 3` forces
`x 1 = 1` through the fraction `2 / 3`. The two-stage absorber with `L = 2`
(`A = 2`) forces `x 2 = 3` from `y (2 + 1) = 7` through the fraction `6 / 7`,
and the two-stage absorber with `L = 1`, `m = 2` (`A = 1 / 2`) forces `x 2 = 3`
from `y (2 + 1) = 7` through the fraction `3 / 7` below one. The two-stage unit
cascade with no entering solute checks that arbitrary stage flows vanish.
-/

namespace DomainsTest.Chemistry.Kremser

open WantedExt.Chemistry.KremserWanted
open scoped Topology

/-- For the two-stage absorber with unit flows, the absorbed flow is the
coefficient times the entering flow. -/
example : (1 : ℝ) * ((2 : ℕ) : ℝ)
    = kremserCoefficient 2 1 * (1 * ((3 : ℕ) : ℝ)) := by
  have hthm := kremser_equation 2 (by norm_num)
    1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun k => ((k : ℕ) : ℝ)) (fun k => ((k : ℕ) : ℝ)) (by simp)
    (by intro k hk; simp only [one_mul]; push_cast; ring)
    (by intro k hk; simp)
  have hA : (1 : ℝ) / (1 * 1) = 1 := by norm_num
  have h := hthm.1
  rw [hA] at h
  exact h

/-- For the two-stage absorber with unit flows, entering solute `y (2 + 1) = 3`
forces the outlet composition `x 2 = 2` through the `A = 1` fraction `2 / 3`. -/
example (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < 2, (1 : ℝ) * x k + 1 * y (k + 2) = 1 * x (k + 1) + 1 * y (k + 1))
    (heq : ∀ k < 2, y (k + 1) = 1 * x (k + 1))
    (hy3 : y (2 + 1) = 3) : x 2 = 2 := by
  have hthm := kremser_equation 2 (by norm_num)
    1 1 1 (by norm_num) (by norm_num) (by norm_num)
    x y hzero hstage heq
  have hq : (0 : ℝ) < 1 * y (2 + 1) := by rw [hy3]; norm_num
  have hA : (1 : ℝ) / (1 * 1) = 1 := by norm_num
  have hval : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
  have h := (hthm.2.1 hq).2 hA
  rw [hy3, hval] at h
  linarith only [h]

/-- The two-stage unit coefficient lies in `[0, 1]`. -/
example : kremserCoefficient 2 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hthm := kremser_equation 2 (by norm_num)
    1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun k => ((k : ℕ) : ℝ)) (fun k => ((k : ℕ) : ℝ)) (by simp)
    (by intro k hk; simp only [one_mul]; push_cast; ring)
    (by intro k hk; simp)
  have hA : (1 : ℝ) / (1 * 1) = 1 := by norm_num
  have h := hthm.2.2.2.1
  rw [hA] at h
  exact h

/-- The two-stage rational expression tends to `2 / 3` at `A = 1`. -/
example : Filter.Tendsto (fun a : ℝ => (a ^ 3 - a) / (a ^ 3 - 1))
    (𝓝[≠] (1 : ℝ)) (𝓝 (2 / 3)) := by
  have hthm := kremser_equation 2 (by norm_num)
    1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun k => ((k : ℕ) : ℝ)) (fun k => ((k : ℕ) : ℝ)) (by simp)
    (by intro k hk; simp only [one_mul]; push_cast; ring)
    (by intro k hk; simp)
  have h := hthm.2.2.2.2
  have e1 : (2 : ℕ) + 1 = 3 := rfl
  rw [e1] at h
  have hval : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
  rw [hval] at h
  exact h

/-- For the one-stage absorber with absorption factor two, the absorbed flow is
the coefficient times the entering flow. -/
example : (2 : ℝ) * ((1 : ℕ) : ℝ)
    = kremserCoefficient 1 2 * (1 * (2 * ((2 : ℕ) : ℝ) - 1)) := by
  have heq2 : ∀ k < 1, (fun j : ℕ => 2 * ((j : ℕ) : ℝ) - 1) (k + 1)
      = 1 * (fun j : ℕ => ((j : ℕ) : ℝ)) (k + 1) := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [one_mul, zero_add, Nat.cast_one]
    norm_num
  have hthm := kremser_equation 1 (by norm_num)
    2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun k => ((k : ℕ) : ℝ)) (fun k => 2 * ((k : ℕ) : ℝ) - 1) (by simp)
    (by intro k hk; simp only [one_mul]; push_cast; ring) heq2
  have hA2 : (2 : ℝ) / (1 * 1) = 2 := by norm_num
  have h := hthm.1
  rw [hA2] at h
  exact h

/-- For the one-stage absorber with absorption factor two, entering solute
`y (1 + 1) = 3` forces the outlet composition `x 1 = 1` through the fraction
`2 / 3`. -/
example (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < 1, (2 : ℝ) * x k + 1 * y (k + 2) = 2 * x (k + 1) + 1 * y (k + 1))
    (heq : ∀ k < 1, y (k + 1) = 1 * x (k + 1))
    (hy2 : y (1 + 1) = 3) : x 1 = 1 := by
  have hthm := kremser_equation 1 (by norm_num)
    2 1 1 (by norm_num) (by norm_num) (by norm_num)
    x y hzero hstage heq
  have hq : (0 : ℝ) < 1 * y (1 + 1) := by rw [hy2]; norm_num
  have hA : (2 : ℝ) / (1 * 1) ≠ 1 := by norm_num
  have hA2 : (2 : ℝ) / (1 * 1) = 2 := by norm_num
  have hval : ((2 : ℝ) ^ (1 + 1) - 2) / ((2 : ℝ) ^ (1 + 1) - 1) = 2 / 3 := by
    norm_num
  have h := (hthm.2.1 hq).1 hA
  rw [hy2, hA2, hval] at h
  linarith only [h]

/-- The one-stage coefficient at absorption factor two lies in `[0, 1]`. -/
example : kremserCoefficient 1 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have heq2 : ∀ k < 1, (fun j : ℕ => 2 * ((j : ℕ) : ℝ) - 1) (k + 1)
      = 1 * (fun j : ℕ => ((j : ℕ) : ℝ)) (k + 1) := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [one_mul, zero_add, Nat.cast_one]
    norm_num
  have hthm := kremser_equation 1 (by norm_num)
    2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun k => ((k : ℕ) : ℝ)) (fun k => 2 * ((k : ℕ) : ℝ) - 1) (by simp)
    (by intro k hk; simp only [one_mul]; push_cast; ring) heq2
  have hA2 : (2 : ℝ) / (1 * 1) = 2 := by norm_num
  have h := hthm.2.2.2.1
  rw [hA2] at h
  exact h

/-- For the two-stage absorber with absorption factor two, entering solute
`y (2 + 1) = 7` forces the outlet composition `x 2 = 3` through the fraction
`6 / 7`. -/
example (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < 2, (2 : ℝ) * x k + 1 * y (k + 2) = 2 * x (k + 1) + 1 * y (k + 1))
    (heq : ∀ k < 2, y (k + 1) = 1 * x (k + 1))
    (hy3 : y (2 + 1) = 7) : x 2 = 3 := by
  have hthm := kremser_equation 2 (by norm_num)
    2 1 1 (by norm_num) (by norm_num) (by norm_num)
    x y hzero hstage heq
  have hq : (0 : ℝ) < 1 * y (2 + 1) := by rw [hy3]; norm_num
  have hA : (2 : ℝ) / (1 * 1) ≠ 1 := by norm_num
  have hA2 : (2 : ℝ) / (1 * 1) = 2 := by norm_num
  have hval : ((2 : ℝ) ^ (2 + 1) - 2) / ((2 : ℝ) ^ (2 + 1) - 1) = 6 / 7 := by
    norm_num
  have h := (hthm.2.1 hq).1 hA
  rw [hy3, hA2, hval] at h
  linarith only [h]

/-- For the two-stage absorber with absorption factor one half, entering solute
`y (2 + 1) = 7` forces the outlet composition `x 2 = 3` through the fraction
`3 / 7`. -/
example (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < 2, (1 : ℝ) * x k + 1 * y (k + 2) = 1 * x (k + 1) + 1 * y (k + 1))
    (heq : ∀ k < 2, y (k + 1) = 2 * x (k + 1))
    (hy3 : y (2 + 1) = 7) : x 2 = 3 := by
  have hthm := kremser_equation 2 (by norm_num)
    1 1 2 (by norm_num) (by norm_num) (by norm_num)
    x y hzero hstage heq
  have hq : (0 : ℝ) < 1 * y (2 + 1) := by rw [hy3]; norm_num
  have hA : (1 : ℝ) / (2 * 1) ≠ 1 := by norm_num
  have hAhalf : (1 : ℝ) / (2 * 1) = 1 / 2 := by norm_num
  have hval : (((1 : ℝ) / 2) ^ (2 + 1) - 1 / 2) / (((1 : ℝ) / 2) ^ (2 + 1) - 1)
      = 3 / 7 := by norm_num
  have h := (hthm.2.1 hq).1 hA
  rw [hy3, hAhalf, hval] at h
  linarith only [h]

/-- With no entering solute, arbitrary stage flows in the two-stage unit cascade
vanish. -/
example (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < 2, (1 : ℝ) * x k + 1 * y (k + 2) = 1 * x (k + 1) + 1 * y (k + 1))
    (heq : ∀ k < 2, y (k + 1) = 1 * x (k + 1))
    (hq0 : (1 : ℝ) * y (2 + 1) = 0) : x 1 = 0 ∧ y 2 = 0 := by
  have hthm := kremser_equation 2 (by norm_num) 1 1 1 (by norm_num) (by norm_num) (by norm_num) x y hzero hstage heq
  have h := hthm.2.2.1 hq0
  have hx1 : (1 : ℝ) * x 1 = 0 := h.1 1 (by norm_num)
  have hy2 : (1 : ℝ) * y 2 = 0 := h.2 1 (by norm_num)
  have e1 : x 1 = 0 := by simpa using hx1
  have e2 : y 2 = 0 := by simpa using hy2
  exact ⟨e1, e2⟩

end DomainsTest.Chemistry.Kremser
