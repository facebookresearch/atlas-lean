/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import MathlibExt.Probability.RandomMatrix.OrthogonalPerturbationLowerTail

/-! A concrete Haar-probability application and a square-separation control. -/

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

private abbrev O2 := Matrix.orthogonalGroup (Fin 2) ℝ

private theorem compactSpace_O2 : CompactSpace O2 := by
  apply isCompact_iff_compactSpace.mp
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_unitary, ?_⟩
  apply (Metric.isBounded_closedBall (x := 0) (r := 1)).subset
  intro U hU
  simpa only [Metric.mem_closedBall, dist_zero_right] using (CStarRing.norm_of_mem_unitary hU).le

private noncomputable def haarO2 : Measure O2 := by
  letI := compactSpace_O2
  exact Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

-- The entries 1 and I have equal modulus, but their complex squares have distance 2.
-- At the smallest allowed dimension and at K = 1, the bound gives a positive threshold
-- whose event has probability at most 1/2 under normalized Haar measure.
private theorem exists_positive_threshold : ∃ t : ℝ, 0 < t ∧
    (haarO2 {U | (Matrix.toEuclideanLin
      (Matrix.diagonal (![1, Complex.I] : Fin 2 → ℂ) + U.val.map Complex.ofReal)).singularValues
        1 ≤ t}).toReal ≤ 1 / 2 := by
  let _ := compactSpace_O2
  obtain ⟨c, C, hc, _, h⟩ := Matrix.orthogonal_perturbation_lower_tail
  let t : ℝ := ((1 / 2 : ℝ) / 4 ^ C) ^ c⁻¹
  have hbase : 0 < (1 / 2 : ℝ) / 4 ^ C := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hbase _
  have hnorm : ∀ i : Fin 2, ‖(![1, Complex.I] : Fin 2 → ℂ) i‖ ≤ (1 : ℝ) := by
    intro i
    fin_cases i <;> simp
  have hgap : ∃ i j : Fin 2,
      (1 / 2 : ℝ) ≤ ‖(![1, Complex.I] : Fin 2 → ℂ) i ^ 2 - ![1, Complex.I] j ^ 2‖ := by
    refine ⟨0, 1, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, Complex.I_sq]
    rw [show (1 : ℂ) - -1 = 2 by norm_num, Complex.norm_ofNat]
    norm_num
  have hhaar : haarO2.IsHaarMeasure := by
    unfold haarO2
    infer_instance
  have hprob : IsProbabilityMeasure haarO2 := ⟨Measure.haarMeasure_self⟩
  have htail := h 2 le_rfl ![1, Complex.I] 1 (1 / 2) le_rfl (by norm_num) (by norm_num)
    hnorm hgap haarO2 hhaar hprob t ht
  refine ⟨t, ht, htail.trans_eq ?_⟩
  have hfour : (1 : ℝ) * (↑(2 : ℕ) : ℝ) / (1 / 2) = 4 := by norm_num
  rw [hfour]
  dsimp [t]
  rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hc.ne', Real.rpow_one]
  exact div_mul_cancel₀ _ (by positivity)

-- Standalone negative control. Distinct antipodal entries have identical squares.
private theorem no_square_gap (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∃ i j : Fin 2, δ ≤ ‖(![1, -1] : Fin 2 → ℂ) i ^ 2 - ![1, -1] j ^ 2‖ := by
  rintro ⟨i, j, hij⟩
  have hsquare (k : Fin 2) : (![1, -1] : Fin 2 → ℂ) k ^ 2 = 1 := by
    fin_cases k <;> norm_num
  rw [hsquare i, hsquare j, sub_self, norm_zero] at hij
  exact hδ.not_ge hij
