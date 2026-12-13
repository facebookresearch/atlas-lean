/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CircleGeometricConnectivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # One long gap distinguishes connectivity from coverage -/

noncomputable section
open MeasureTheory Finset Filter Topology ProbabilityTheory.RandomCircleArcs
open MathlibExt.Combinatorics.CircleGeometricConnectivity
namespace MathlibExtTest.CircleGeometricConnectivity

private abbrev μ := startLaw (Fin 4)
private abbrev r : ℝ := 1 / 3
private lemma atoms : μ.real {x | gapCount r x = 0} = 1 / 27 ∧
    μ.real {x | gapCount r x = 1} = 20 / 27 ∧ μ.real {x | gapCount r x = 2} = 6 / 27 := by
  have f (j) := measureReal_gapCount_eq (by decide : 1 ≤ 4) (by norm_num : 0 < r)
    (by norm_num : r < 1) j
  have z := f 0; have o := f 1; have t := f 2
  norm_num [r, show Icc 0 3 = ({0, 1, 2, 3} : Finset ℕ) by decide,
    show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    show Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Nat.choose] at z o t
  exact ⟨z, o, t.trans (by norm_num)⟩

example : μ.real {x | (graph r x).Connected} = 7 / 9 ∧
    μ.real {x | CoversCircle r univ x} = 1 / 27 ∧
    μ.real {x | components r x = 2} = 2 / 9 ∧
    (∫ x, (components r x : ℝ) ∂μ) = 11 / 9 := by
  have pos : 0 < r := by norm_num
  have lt : r < 1 := by norm_num
  have n : 0 < 4 := by decide
  have cov : μ.real {x | CoversCircle r univ x} = 1 / 27 := by
    rw [show {x : Fin 4 → ℝ | CoversCircle r univ x} = {x | gapCount r x = 0} by
      ext x; exact (gapCount_eq_zero_iff pos lt x).symm]; exact atoms.1
  refine ⟨?_, cov, ?_, ?_⟩
  · rw [finite_connectivity 4 n r pos lt]
    have e (g : ℕ) := measureReal_gapCount_eq (by decide : 1 ≤ 4) pos lt g
    simp_rw [← e]; rw [sum_range_succ, sum_range_succ, sum_range_zero];
    rw [atoms.1, atoms.2.1]; norm_num
  · rw [component_atom_eq 4 n r lt 2 (by decide), atoms.2.2]; norm_num
  · rw [mean_components 4 n r pos lt, cov]; norm_num

-- These two labels are farther than 1/8 apart on the line, but are adjacent
-- across the origin on the circle. At antipodal positions they are disconnected.
private def wrap : Fin 2 → ℝ := ![1 / 20, 19 / 20]
private def antipodal : Fin 2 → ℝ := ![0, 1 / 2]
example : (graph (1 / 8) wrap).Adj 0 1 ∧ ¬ (graph (1 / 4) antipodal).Adj 0 1 := by
  change ((0 : Fin 2) ≠ 1 ∧ (Int.fract (19/20 - 1/20 : ℝ) ≤ 1/8 ∨
    Int.fract (1/20 - 19/20 : ℝ) ≤ 1/8)) ∧ ¬ ((0 : Fin 2) ≠ 1 ∧
      (Int.fract (1/2 - 0 : ℝ) ≤ 1/4 ∨ Int.fract (0 - 1/2 : ℝ) ≤ 1/4))
  norm_num [Int.fract]
example : components (1 / 4) antipodal = 2 := by
  have valid (i : Fin 2) : antipodal i ∈ Set.Ico 0 1 := by fin_cases i <;> norm_num [antipodal]
  have inj : Function.Injective antipodal := by
    intro i j h; fin_cases i <;> fin_cases j <;> norm_num [antipodal] at *
  have g (i : Fin 2) : IsGapAfter (1 / 4) univ antipodal i := by
    intro j _; fin_cases i <;> fin_cases j <;> norm_num [antipodal, Int.fract]
  rw [components_eq 2 (by decide) _ (by norm_num) _ valid inj]
  have all : {i : Fin 2 | IsGapAfter (1 / 4) univ antipodal i} = Set.univ := Set.eq_univ_of_forall g
  rw [gapCount, all, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

-- For tied positions, the physical gap can be marked by both vertices, so the
-- gap census is not a pointwise component count without the distinctness hypothesis.
example : gapCount (1 / 4) (fun _ : Fin 2 ↦ (0 : ℝ)) = 2 ∧
    (graph (1 / 4) (fun _ : Fin 2 ↦ (0 : ℝ))).Connected := by
  constructor
  · simp [gapCount, IsGapAfter]
  · apply (graph (1 / 4) (fun _ : Fin 2 ↦ (0 : ℝ))).connected_iff_exists_forall_reachable.mpr
    refine ⟨0, ?_⟩; intro i
    by_cases e : i = 0
    · subst i; exact .refl _
    · exact (show (graph (1 / 4) (fun _ : Fin 2 ↦ (0 : ℝ))).Adj 0 i from
        ⟨Ne.symm e, Or.inl (by norm_num)⟩).reachable

-- At the zero-offset radius, connectivity and coverage limit to 2/e and 1/e.
example : ∃ r : ℕ → ℝ,
    Tendsto (fun n ↦ (startLaw (Fin n)).real {x | (graph (r n) x).Connected}) atTop
        (𝓝 (2 * Real.exp (-1))) ∧
      Tendsto (fun n ↦ (startLaw (Fin n)).real {x | CoversCircle (r n) univ x}) atTop
        (𝓝 (Real.exp (-1))) := by
  let r (n : ℕ) := Real.log n / n
  have h : Tendsto (fun n : ℕ ↦ n * r n - Real.log n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [r]; field_simp; ring
  have v := connectivity_window r 0 h; norm_num at v; exact ⟨r, v⟩

end MathlibExtTest.CircleGeometricConnectivity
