/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CategoricalProjection
import Mathlib.Tactic.NormNum

/-!
# Tests for the categorical projection onto a fixed grid

* **Hat functions** on the unevenly spaced grid `0 < 1 < 3`: values on both sides of the middle
  hat, at the grid points and outside the grid.
* **Dirac masses:** interpolation between two points, unchanged at the first, an interior and the
  last point, the nearest endpoint outside the grid, and the one-point grid.
* **Distribution function:** below the grid, at the last point and at the left end of a gap.
* **Negative controls:** repeated points, a Dirac mass off the grid, and the strict inequalities
  `t < z₁` and `t < z_{i+1}` of the distribution-function cases.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Integration MathlibExt.Probability.CategoricalProjection MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.CategoricalProjection

/-- The unevenly spaced grid `0 < 1 < 3`, a partition of `[0, 3]`. -/
noncomputable abbrev grid3 : Partition 0 3 where
  n := 2
  points := ![0, 1, 3]
  ordered := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i <;> norm_num
  first := rfl
  last := rfl

/-- The grid with the one point `5`, `K = 1`, a partition of `[5, 5]`. -/
noncomputable abbrev grid1 : Partition 5 5 where
  n := 0
  points := ![5]
  ordered := Fin.strictMono_iff_lt_succ.2 fun i ↦ i.elim0
  first := rfl
  last := rfl

/-- The grid `0 < 1`, a partition of `[0, 1]`. -/
noncomputable abbrev grid2 : Partition 0 1 where
  n := 1
  points := ![0, 1]
  ordered := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i; simp
  first := rfl
  last := rfl

private noncomputable def diracP (y : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac y, inferInstance⟩

-- Hat values on an uneven grid: the middle hat rises over `[0, 1]` and falls over `[1, 3]`.
example : gridHat grid3 1 (1 / 2) = 1 / 2 := by
  have h := gridHat_succ_of_mem grid3 (0 : Fin 2) (w := 1 / 2) (by norm_num)
    (by norm_num)
  simpa using h

example : gridHat grid3 1 2 = 1 / 2 := by
  have h := gridHat_castSucc_of_mem grid3 (1 : Fin 2) (w := 2) (by norm_num)
    (by norm_num)
  simp at h
  rw [h]; norm_num

-- Boundary: at its own grid point a hat equals `1`, and the neighbouring hat equals `0`.
example : gridHat grid3 1 1 = 1 := by
  have h := gridHat_succ_of_mem grid3 (0 : Fin 2) (w := 1) (by norm_num) (by norm_num)
  simpa using h

example : gridHat grid3 0 1 = 0 := by
  have h := gridHat_castSucc_of_mem grid3 (0 : Fin 2) (w := 1) (by norm_num) (by norm_num)
  simpa using h

-- Outside the grid, the end hats carry all the mass.
example : gridHat grid3 0 (-5) = 1 := gridHat_zero_of_le grid3 (by norm_num)

example : gridHat grid3 (Fin.last 2) 10 = 1 :=
  gridHat_last_of_ge grid3 (by rw [grid3.last]; norm_num)

-- A Dirac mass between two grid points is split by linear interpolation.
example : categoricalProjMeasure grid3 (Measure.dirac 2) =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3 := by
  have h := categoricalProjMeasure_dirac_of_mem_Ioc grid3 (1 : Fin 2) (y := 2) (by norm_num)
    (by norm_num)
  have half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h]
  norm_num [half]

-- Boundary: a Dirac mass at a grid point, the first, an interior one or the last, is unchanged.
example : categoricalProjMeasure grid3 (Measure.dirac 0) = Measure.dirac 0 := by
  simpa using categoricalProjMeasure_dirac_of_le_left grid3 (y := 0) (by norm_num)

example : categoricalProjMeasure grid3 (Measure.dirac 1) = Measure.dirac 1 := by
  have h := categoricalProjMeasure_dirac_of_mem_Ioc grid3 (0 : Fin 2) (y := 1) (by norm_num)
    (by norm_num)
  rw [h]
  simp

example : categoricalProjMeasure grid3 (Measure.dirac 3) = Measure.dirac 3 := by
  have h := categoricalProjMeasure_dirac_of_mem_Ioc grid3 (1 : Fin 2) (y := 3) (by norm_num)
    (by norm_num)
  rw [h]
  simp
  norm_num

-- Mass outside the grid goes to the nearest endpoint.
example : categoricalProjMeasure grid3 (Measure.dirac (-7)) = Measure.dirac 0 := by
  simpa using categoricalProjMeasure_dirac_of_le_left grid3 (y := -7) (by norm_num)

example : categoricalProjMeasure grid3 (Measure.dirac 8) = Measure.dirac 3 := by
  simpa using categoricalProjMeasure_dirac_of_right_lt grid3 (y := 8) (by norm_num)

-- Negative control: the projection is not the identity off the grid; `δ₂` loses the point `2`.
example : categoricalProjMeasure grid3 (Measure.dirac 2) {2} ≠ Measure.dirac 2 {2} := by
  rw [categoricalProjMeasure_apply grid3, Measure.dirac_apply_of_mem (Set.mem_singleton 2)]
  simp [grid3, Fin.sum_univ_succ]

-- With one grid point (`K = 1`), every Dirac mass is sent to the Dirac mass at that point.
example (y : ℝ) : categoricalProjMeasure grid1 (Measure.dirac y) = Measure.dirac 5 := by
  rcases le_or_gt y 5 with h | h
  · simpa using categoricalProjMeasure_dirac_of_le_left grid1 (y := y) (by simpa using h)
  · simpa using categoricalProjMeasure_dirac_of_right_lt grid1 (y := y) (by simpa using h)

-- Negative control: points that repeat do not form a grid.
example : ¬ StrictMono (![0, 0] : Fin 2 → ℝ) := by
  intro h
  have := h (show (0 : Fin 2) < 1 by decide)
  simp at this

-- The projection of a measure that is not a probability measure scales with it.
example (y : ℝ) : categoricalProjMeasure grid3 ((2 : ℝ≥0∞) • Measure.dirac y) =
    (2 : ℝ≥0∞) • categoricalProjMeasure grid3 (Measure.dirac y) :=
  categoricalProjMeasure_smul grid3 2 _

-- A mixture of two Dirac masses is projected term by term.
example (y y' : ℝ) :
    categoricalProjMeasure grid3
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac y + (2⁻¹ : ℝ≥0∞) • Measure.dirac y') =
      (2⁻¹ : ℝ≥0∞) • categoricalProjMeasure grid3 (Measure.dirac y) +
        (2⁻¹ : ℝ≥0∞) • categoricalProjMeasure grid3 (Measure.dirac y') := by
  rw [categoricalProjMeasure_add grid3, categoricalProjMeasure_smul grid3,
    categoricalProjMeasure_smul grid3]

-- Distribution function: `0` strictly below the grid, `1` from the last point on.
example (ν : ProbabilityMeasure ℝ) :
    ProbabilityTheory.cdf (categoricalProj grid3 ν : Measure ℝ) (-1) = 0 :=
  cdf_categoricalProj_of_lt_left grid3 ν (by norm_num)

example (ν : ProbabilityMeasure ℝ) :
    ProbabilityTheory.cdf (categoricalProj grid3 ν : Measure ℝ) 3 = 1 :=
  cdf_categoricalProj_of_right_le grid3 ν (by norm_num)

-- Boundary: the averaging formula holds at the left end `t = z_i` of a gap.
example (ν : ProbabilityMeasure ℝ) :
    ProbabilityTheory.cdf (categoricalProj grid3 ν : Measure ℝ) 1 =
      (3 - 1)⁻¹ * ∫ s in (1 : ℝ)..3, ProbabilityTheory.cdf (ν : Measure ℝ) s := by
  have h := cdf_categoricalProj_of_mem_Ico grid3 ν (1 : Fin 2) (t := 1) (by norm_num) (by norm_num)
  simpa using h

-- Negative control: the averaging formula fails at the right end `t = z_{i+1}`. For `δ₁` on the
-- grid `0 < 1`, the distribution function of the projection is `1` at `1`, while the average of
-- the distribution function of `δ₁` over `[0, 1]` is `0` (its value at `1 / 2`).
example : ProbabilityTheory.cdf (categoricalProj grid2 (diracP 1) : Measure ℝ) 1 ≠
    (1 - 0)⁻¹ * ∫ s in (0 : ℝ)..1, ProbabilityTheory.cdf (diracP 1 : Measure ℝ) s := by
  have hproj : (categoricalProj grid2 (diracP 1) : Measure ℝ) = Measure.dirac 1 := by
    have h := categoricalProjMeasure_dirac_of_mem_Ioc grid2 (0 : Fin 1) (y := 1) (by norm_num)
      (by norm_num)
    rw [coe_categoricalProj, show (diracP 1 : Measure ℝ) = Measure.dirac 1 from rfl, h]
    simp
  have hhalf :
      ProbabilityTheory.cdf (categoricalProj grid2 (diracP 1) : Measure ℝ) (1 / 2) = 0 := by
    rw [hproj, ProbabilityTheory.cdf_eq_real]
    simp [Measure.real]
    norm_num
  have hmid := cdf_categoricalProj_of_mem_Ico grid2 (diracP 1) (0 : Fin 1) (t := 1 / 2)
    (by norm_num) (by norm_num)
  rw [hhalf] at hmid
  have e0 : grid2.points (Fin.castSucc 0) = 0 := rfl
  have e1 : grid2.points (Fin.succ 0) = 1 := rfl
  rw [e0, e1] at hmid
  rw [cdf_categoricalProj_of_right_le grid2 (diracP 1) (by norm_num), ← hmid]
  norm_num

-- Negative control: `cdf_categoricalProj_of_lt_left` needs `t < z₁` strictly. The projection of
-- `δ₀` on the grid `0 < 1 < 3` is `δ₀`, whose distribution function is `1`, not `0`, at `t = 0`.
example : ProbabilityTheory.cdf (categoricalProj grid3 (diracP 0) : Measure ℝ) 0 ≠ 0 := by
  rw [coe_categoricalProj, show (diracP 0 : Measure ℝ) = Measure.dirac 0 from rfl,
    categoricalProjMeasure_dirac_of_le_left grid3 le_rfl, ProbabilityTheory.cdf_eq_real]
  simp [Measure.real]

end MathlibExtTest.Probability.CategoricalProjection
