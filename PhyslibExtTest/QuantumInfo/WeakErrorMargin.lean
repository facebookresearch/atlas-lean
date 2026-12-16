/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.WeakErrorMargin

noncomputable section
open PhyslibExt.QuantumInfo.WeakErrorMargin
namespace PhyslibExtTest.QuantumInfo.WeakErrorMargin

/-- Success probabilities of all admissible measurements, not just the attaining family. -/
private abbrev feasible (x y : Ket (Fin 2)) (m : ℝ) :=
  {s : ℝ | ∃ M : POVM (Fin 3) (Fin 2), (rates M x y).2 ≤ m ∧ (rates M x y).1 = s}

private lemma optimum (x y : Ket (Fin 2)) (c m s : ℝ) (hc : ‖Braket.dot x y‖ = c)
    (hm : m ∈ Set.Icc 0 1) (h : value c m = s) : IsGreatest (feasible x y m) s :=
  by simpa only [hc, h] using maximum_success x y m hm.1

/-- Pair with overlap magnitude three fifths and a nontrivial global phase on the second ket. -/
private def tilted : Ket (Fin 2) :=
  ⟨![⟨0, 3 / 5⟩, ⟨0, 4 / 5⟩], by norm_num [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]⟩
/-- The reference state occupies the first computational basis vector. -/
private abbrev ket0 := Ket.basis (0 : Fin 2)
/-- An orthogonal alternative for the zero-overlap check. -/
private abbrev ket1 := Ket.basis (1 : Fin 2)
private lemma tilt_overlap : ‖Braket.dot ket0 tilted‖ = 3 / 5 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [ket0, tilted, Ket.basis, Braket.dot, Ket.to_bra, Ket.apply, Bra.apply,
    Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
private lemma discriminant : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)

-- The unambiguous endpoint and a strictly interior error budget.
example : IsGreatest (feasible ket0 tilted 0) (2 / 5) := by
  apply optimum _ _ _ _ _ tilt_overlap (by constructor <;> norm_num)
  rw [value, discriminant, ite_eq_left (by norm_num), Real.sqrt_zero, zero_add,
    Real.sq_sqrt (by norm_num)]; norm_num
example : IsGreatest (feasible ket0 tilted (1 / 40)) (5 / 8) := by
  apply optimum _ _ _ _ _ tilt_overlap (by constructor <;> norm_num)
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 40)
  have scale : Real.sqrt (1 - 3 / 5) = 4 * Real.sqrt (1 / 40) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).2; nlinarith only [sq]
  rw [value, discriminant, ite_eq_left (by norm_num), scale]; nlinarith only [sq]

-- At the change of regime and above it, success is the same Helstrom value.
example : IsGreatest (feasible ket0 tilted (1 / 10)) (9 / 10) := by
  apply optimum _ _ _ _ _ tilt_overlap (by constructor <;> norm_num)
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have scale : Real.sqrt (1 - 3 / 5) = 2 * Real.sqrt (1 / 10) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).2; nlinarith only [sq]
  rw [value, discriminant, ite_eq_left (by norm_num), scale]; nlinarith only [sq]
example : IsGreatest (feasible ket0 tilted (1 / 5)) (9 / 10) := by
  apply optimum _ _ _ _ _ tilt_overlap (by constructor <;> norm_num)
  rw [value, discriminant, ite_eq_right (by norm_num)]; norm_num

-- Orthogonal inputs never need the error budget. Coincident rays with budget 1/4 can
-- succeed only 1/4 of the time; permitting errors above 1/2 no longer helps.
example (m : ℝ) (hm : m ∈ Set.Icc 0 1) : IsGreatest (feasible ket0 ket1 m) 1 := by
  have h : ‖Braket.dot ket0 ket1‖ = 0 := by
    norm_num [ket0, ket1, Ket.basis, Braket.dot, Ket.to_bra, Ket.apply, Bra.apply, Fin.sum_univ_two]
  apply optimum _ _ _ _ _ h hm; unfold value; split_ifs with lo
  · have z : m = 0 := by norm_num at lo; exact le_antisymm lo hm.1
    norm_num [z]
  · norm_num
example (m : ℝ) (hm : m ∈ Set.Icc 0 1) :
    IsGreatest (feasible ket0 ket0 m) (min m (1 / 2)) := by
  have h : ‖Braket.dot ket0 ket0‖ = 1 := by
    norm_num [ket0, Ket.basis, Braket.dot, Ket.to_bra, Ket.apply, Bra.apply, Fin.sum_univ_two]
  apply optimum _ _ _ _ _ h hm; norm_num [value, Real.sq_sqrt hm.1]; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

end PhyslibExtTest.QuantumInfo.WeakErrorMargin
