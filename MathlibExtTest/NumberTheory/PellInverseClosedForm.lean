/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PellInverseClosedForm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.RealSqrt

namespace MetaMathlibExt.pell_inverse_closed_form

private def fundamental : Pell.Solution₁ 3 := .mk 2 1 (by decide)

private theorem isFundamental : Pell.IsFundamental fundamental :=
  ⟨by decide, by decide, fun {_} hb => hb⟩

-- At x = 1 the inner coordinate is 1 and the logarithm gives exponent zero.
example : pellU 3 2 1 0 + pellV 3 2 1 0 = 1 := by
  have h := (pell_inverse_closed_form isFundamental (x := 1) le_rfl).2
  norm_num [fundamental] at h
  exact h

-- At x = 3 the formula recovers the exponent of the fundamental solution (2, 1).
example : pellU 3 2 1 1 + pellV 3 2 1 1 = 3 := by
  have h := (pell_inverse_closed_form isFundamental (x := 3) (by norm_num)).2
  have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith [Real.sqrt_nonneg 3])
  norm_num [fundamental, hlog.ne'] at h
  exact h

-- At t = 0, the floor formula gives zero at the lower endpoint x = 1.
example :
    ⌊(Real.log (⌊(1 : ℝ)⌋ : ℝ) + Real.log (2 * Real.sqrt 3 / (1 + Real.sqrt 3))) /
      Real.log (2 + Real.sqrt 3)⌋ = 0 := by
  have h := pell_inverse_floor isFundamental (x := 1) (t := 0) le_rfl le_rfl (by
    rw [pellU_zero, pellV_zero, add_zero])
  simpa [fundamental] using h.symm

-- The first positive Pell threshold x = 3 must be included in the next floor interval.
example :
    ⌊(Real.log (⌊(3 : ℝ)⌋ : ℝ) + Real.log (2 * Real.sqrt 3 / (1 + Real.sqrt 3))) /
      Real.log (2 + Real.sqrt 3)⌋ = 1 := by
  have h := pell_inverse_floor isFundamental (x := 3) (t := 1) (by norm_num) zero_le_one (by
    have h := pellU_pellV_natCast isFundamental 1
    simp only [Nat.cast_one, pow_one] at h
    rw [h.1, h.2]
    norm_num [fundamental])
  simpa [fundamental] using h.symm

-- Below 1 the integral L¹ norm forces both coordinates to vanish.
example : {p : ℤ × ℤ | p.1 ^ 2 - 3 * p.2 ^ 2 = 1 ∧
    ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 1 / 2} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ ⟨h, hbound⟩
  have hs : |x| + |y| < (1 : ℤ) := by
    exact_mod_cast (hbound.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  have hx := abs_le.mp (show |x| ≤ 0 by have := abs_nonneg y; omega)
  have hy := abs_le.mp (show |y| ≤ 0 by have := abs_nonneg x; omega)
  have hx0 : x = 0 := by omega
  have hy0 : y = 0 := by omega
  norm_num [hx0, hy0] at h

-- Exhaust the integral box [-3, 3]², including the points on the diamond's boundary.
example :
    let Q : Set (ℤ × ℤ) := {p | p.1 ^ 2 - 3 * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 3}
    Q = ({(1, 0), (-1, 0), (2, 1), (-2, 1), (2, -1), (-2, -1)} : Finset (ℤ × ℤ)) ∧
      Q.ncard = 6 := by
  intro Q
  let expected : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (2, 1), (-2, 1), (2, -1), (-2, -1)}
  have heq : Q = ↑expected := by
    ext ⟨x, y⟩
    simp only [Q, Set.mem_ofPred_eq, expected, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hbound⟩
      have hb : |x| + |y| ≤ (3 : ℤ) := by exact_mod_cast hbound
      have hax : |x| ≤ 3 := (le_add_of_nonneg_right (abs_nonneg y)).trans hb
      have hay : |y| ≤ 3 := (le_add_of_nonneg_left (abs_nonneg x)).trans hb
      obtain ⟨hxl, hxu⟩ := abs_le.mp hax
      obtain ⟨hyl, hyu⟩ := abs_le.mp hay
      interval_cases x <;> interval_cases y <;> norm_num at h
      all_goals norm_num
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        norm_num
  exact ⟨heq, by rw [heq, Set.ncard_coe_finset]; decide⟩

-- The public theorem can use the exact integer threshold without an inverse witness.
example :
    ({p : ℤ × ℤ | p.1 ^ 2 - 3 * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 3}).ncard =
      2 + 4 * (⌊(Real.log (⌊(3 : ℝ)⌋ : ℝ) + Real.log (2 * Real.sqrt 3 / (1 + Real.sqrt 3))) /
        Real.log (2 + Real.sqrt 3)⌋ : ℤ) := by
  have h := ((pell_solutions_in_rotated_square_explicit isFundamental 3).2 (by norm_num)).2
  simpa [fundamental] using h

-- The inner floor is essential: at 2.99 the two formulas round to different exponents.
private theorem cutoff_299 :
    let C := Real.log (2 * Real.sqrt 3 / (1 + Real.sqrt 3))
    let L := Real.log (2 + Real.sqrt 3)
    ⌊(Real.log (⌊(299 / 100 : ℝ)⌋ : ℝ) + C) / L⌋ = (0 : ℤ) ∧
      ⌊(Real.log (299 / 100) + C) / L⌋ = (1 : ℤ) := by
  intro C L
  let r := Real.sqrt 3
  let q := 2 * r / (1 + r)
  let E := 2 + r
  have hr₀ : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr₂ : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrl : 17 / 10 < r := by nlinarith [sq_nonneg (r - 17 / 10)]
  have hru : r < 2 := by nlinarith [sq_nonneg (r - 2)]
  have hd : 0 < 1 + r := by positivity
  have hq : 0 < q := div_pos (by positivity) hd
  have hE : 1 < E := by dsimp [E]; linarith
  have hlog (x : ℝ) (hx : 0 < x) : (Real.log x + C) / L = Real.logb E (x * q) := by
    change (Real.log x + Real.log q) / Real.log E = _
    rw [← Real.log_mul hx.ne' hq.ne', Real.log_div_log]
  have hmul (x : ℝ) : x * q = (x * (2 * r)) / (1 + r) := (mul_div_assoc _ _ _).symm
  refine ⟨?_, ?_⟩
  · have hinner : ⌊(299 / 100 : ℝ)⌋ = (2 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      norm_num
    rw [hinner, Int.cast_ofNat, hlog 2 (by norm_num)]
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_zero, zero_add]
    constructor
    · apply Real.logb_nonneg hE
      rw [hmul, le_div_iff₀ hd]
      linarith
    · apply (Real.logb_lt_iff_lt_rpow hE (by positivity)).2
      rw [Real.rpow_one, hmul, div_lt_iff₀ hd]
      dsimp only [E]
      nlinarith
  · rw [hlog (299 / 100) (by norm_num)]
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_one]
    constructor
    · apply (Real.le_logb_iff_rpow_le hE (by positivity)).2
      rw [Real.rpow_one, hmul, le_div_iff₀ hd]
      dsimp only [E]
      nlinarith
    · apply (Real.logb_lt_iff_lt_rpow hE (by positivity)).2
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        hmul, div_lt_iff₀ hd]
      have hE₂ : E ^ 2 = 7 + 4 * r := by dsimp only [E]; nlinarith
      rw [hE₂]
      nlinarith

-- Independently exhaust the integer box [-2, 2]² below the first positive threshold.
example :
    let Q : Set (ℤ × ℤ) := {p | p.1 ^ 2 - 3 * p.2 ^ 2 = 1 ∧
      ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 299 / 100}
    Q = {(1, 0), (-1, 0)} ∧ Q.ncard = 2 := by
  intro Q
  have heq : Q = {(1, 0), (-1, 0)} := by
    ext ⟨x, y⟩
    simp only [Q, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hbound⟩
      have hb : |x| + |y| < (3 : ℤ) := by
        exact_mod_cast hbound.trans_lt (by norm_num : (299 / 100 : ℝ) < 3)
      have hax : |x| ≤ 2 := by have := abs_nonneg y; omega
      have hay : |y| ≤ 2 := by have := abs_nonneg x; omega
      obtain ⟨hxl, hxu⟩ := abs_le.mp hax
      obtain ⟨hyl, hyu⟩ := abs_le.mp hay
      interval_cases x <;> interval_cases y <;> norm_num at hp
      all_goals norm_num at hb
      all_goals norm_num
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  exact ⟨heq, by rw [heq]; exact Set.ncard_pair (by decide)⟩

-- The public count agrees with the independently evaluated cutoff just below 3.
example :
    ({p : ℤ × ℤ | p.1 ^ 2 - 3 * p.2 ^ 2 = 1 ∧
      ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 299 / 100}).ncard = 2 := by
  have h := ((pell_solutions_in_rotated_square_explicit isFundamental (299 / 100)).2
    (by norm_num)).2
  have hc := cutoff_299.1
  simp only [fundamental, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk, Int.cast_one, Int.cast_ofNat,
    one_mul, hc, mul_zero, add_zero] at h
  exact_mod_cast h

end MetaMathlibExt.pell_inverse_closed_form
