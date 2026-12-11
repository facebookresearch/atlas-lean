/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SmoothedKomlos

/-!
# Clients for the smoothed Komlós discrepancy theorem
-/

open Filter MeasureTheory ProbabilityTheory
open MatrixDiscrepancy
open scoped BigOperators Topology

namespace MathlibExtTest.SmoothedKomlos

private def firstRowMatrix (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ :=
  fun i _ => if i.val = 0 then 1 else 0

private theorem columnAdmissible_firstRowMatrix (d n : ℕ) :
    ColumnAdmissible (firstRowMatrix d n) := by
  cases d with
  | zero => simp [ColumnAdmissible, firstRowMatrix]
  | succ d =>
    intro j
    simp [firstRowMatrix]

private theorem tendsto_cubicColumns_growth :
    Tendsto (fun d : ℕ => ((d ^ 3 : ℕ) : ℝ) * (1 : ℝ) ^ (4 / 3 : ℝ) /
      ((d : ℝ) * Real.log (d : ℝ))) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with d hd
  have hd' : 1 < (d : ℝ) := Nat.one_lt_cast.mpr hd
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans hd'
  simp only [Nat.cast_pow, Real.one_rpow, mul_one]
  rw [le_div_iff₀ (mul_pos hd0 (Real.log_pos hd'))]
  have hlog : Real.log (d : ℝ) ≤ d :=
    (Real.log_le_sub_one_of_pos hd0).trans (by linarith)
  calc
    (d : ℝ) * ((d : ℝ) * Real.log (d : ℝ)) ≤ (d : ℝ) * ((d : ℝ) * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hd0.le) hd0.le
    _ = (d : ℝ) ^ 3 := by ring

-- Apply the theorem to a concrete nonzero admissible family with noise at the
-- allowed upper endpoint. Use the existing discrepancy API to recover signings.
private theorem cubicColumns_smoothed_signing :
    Tendsto
      (fun d : ℕ => (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin (d ^ 3) =>
        gaussianReal 0 (Real.toNNReal (1 / (d : ℝ))))
        {R | ∃ x : Fin (d ^ 3) → Fin 2,
          ENNReal.ofReal ‖(firstRowMatrix d (d ^ 3) + Matrix.of R).mulVec
            (fun j => signValue (x j))‖ ≤ ENNReal.ofReal (d : ℝ)⁻¹})
      atTop (𝓝 1) := by
  simpa only [discrepancy_le_iff, one_pow] using
    tendsto_measure_discrepancy_add_gaussian_le_inv (fun _ => 1) (fun d => d ^ 3)
      (fun d => firstRowMatrix d (d ^ 3)) (fun _ => zero_lt_one) (fun _ => le_rfl)
      tendsto_cubicColumns_growth (fun d => columnAdmissible_firstRowMatrix d (d ^ 3))

-- At d = n = 1 the bound includes equality, attained when the noise is zero.
private theorem singleton_zero_noise_mem : (0 : Fin 1 → Fin 1 → ℝ) ∈
    {R | discrepancy (firstRowMatrix 1 1 + Matrix.of R) ≤
      ENNReal.ofReal (1 : ℝ)⁻¹} := by
  change discrepancy (firstRowMatrix 1 1 + 0) ≤ _
  have hM : firstRowMatrix 1 1 = fun _ _ => (1 : ℝ) := by
    ext i j
    fin_cases i
    rfl
  rw [add_zero, hM, discrepancy_unit]
  norm_num

-- With the same deterministic matrix, adding one puts the sample outside the event.
private theorem singleton_unit_noise_notMem : (fun _ _ : Fin 1 => (1 : ℝ)) ∉
    {R | discrepancy (firstRowMatrix 1 1 + Matrix.of R) ≤
      ENNReal.ofReal (1 : ℝ)⁻¹} := by
  intro h
  obtain ⟨x, hx⟩ := (discrepancy_le_iff _ _).mp h
  have hi := norm_le_pi_norm
    ((firstRowMatrix 1 1 + Matrix.of (fun _ _ : Fin 1 => (1 : ℝ))).mulVec
      (fun j => signValue (x j))) (0 : Fin 1)
  have hnorm := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx
  have hrow := hi.trans hnorm
  norm_num [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply, firstRowMatrix,
    Real.norm_eq_abs, abs_mul] at hrow

end MathlibExtTest.SmoothedKomlos
