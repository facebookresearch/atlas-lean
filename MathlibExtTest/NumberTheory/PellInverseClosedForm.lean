/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PellInverseClosedForm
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

end MetaMathlibExt.pell_inverse_closed_form
