/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomCircleArcs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for random arcs on a circle

Three arcs of length `1/4` starting at `0`, `3/10` and `1/2` exercise the gap predicate (arcs `0`
and `2` are followed by a gap, arc `1` is not, since arc `2` starts `1/5` after it), the gap count
and the covered points. Two-arc fixtures check the closed right end and the open left end of the
window, a window that wraps around `1`, and the role of the set of present arcs; three arcs of
length `2/5` starting at `0`, `1/3` and `2/3` cover the circle, and an arc contains its starting
point. The uniform starting points are checked on products of intervals, computed from the product
measure, and Stevens' theorem, the probability for specified arcs and the complete-coverage
probability are instantiated on small cases.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory.RandomCircleArcs

namespace MathlibExtTest.Probability.RandomCircleArcs

private lemma Iio_inter_Ico_zero_one {c : ℝ} (hc : c ≤ 1) : Iio c ∩ Ico (0 : ℝ) 1 = Ico 0 c := by
  ext t
  simp only [mem_inter_iff, mem_Iio, mem_Ico]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1, by linarith⟩

private lemma Ici_inter_Ico_zero_one {c : ℝ} (hc : 0 ≤ c) : Ici c ∩ Ico (0 : ℝ) 1 = Ico c 1 := by
  ext t
  simp only [mem_inter_iff, mem_Ici, mem_Ico]
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith, h2⟩

/-- **Three test arcs.** Starting points `0`, `3/10` and `1/2`. -/
noncomputable def x3 : Fin 3 → ℝ := ![0, 3 / 10, 1 / 2]

/-- Arc `0` is followed by a gap: arcs `1` and `2` start `3/10` and `1/2` after it. -/
example : IsGapAfter (1 / 4) Finset.univ x3 0 := by
  intro j _
  fin_cases j <;> norm_num [x3, Int.fract]

/-- Arc `1` is not followed by a gap: arc `2` starts `1/5` after it. -/
example : ¬ IsGapAfter (1 / 4) Finset.univ x3 1 := by
  intro h
  have := h 2 (Finset.mem_univ _)
  norm_num [x3, Int.fract] at this

/-- Arc `2` is followed by a gap: arcs `0` and `1` start `1/2` and `4/5` after it, around `1`. -/
example : IsGapAfter (1 / 4) Finset.univ x3 2 := by
  intro j _
  fin_cases j <;> norm_num [x3, Int.fract]

/-- Exactly the arcs `0` and `2` are followed by a gap, so the gap count is `2`. -/
example : gapCount (1 / 4) x3 = 2 := by
  have h0 : IsGapAfter (1 / 4) Finset.univ x3 0 := by
    intro j _
    fin_cases j <;> norm_num [x3, Int.fract]
  have h1 : ¬ IsGapAfter (1 / 4) Finset.univ x3 1 := by
    intro h
    have := h 2 (Finset.mem_univ _)
    norm_num [x3, Int.fract] at this
  have h2 : IsGapAfter (1 / 4) Finset.univ x3 2 := by
    intro j _
    fin_cases j <;> norm_num [x3, Int.fract]
  have : {i | IsGapAfter (1 / 4) Finset.univ x3 i} = ({0, 2} : Set (Fin 3)) := by
    ext i
    fin_cases i
    · exact iff_of_true h0 (by simp)
    · exact iff_of_false h1 (by simp)
    · exact iff_of_true h2 (by simp)
  rw [gapCount, this, Set.ncard_pair (by decide)]

/-- The window is closed on the right: an arc starting exactly `a` later closes the gap. -/
example : ¬ IsGapAfter (1 / 4) Finset.univ ![0, 1 / 4] 0 := by
  intro h
  have := h 1 (Finset.mem_univ _)
  norm_num [Int.fract] at this

/-- The window is open on the left: an arc with the same starting point does not close it. -/
example : IsGapAfter (1 / 4) Finset.univ ![1 / 5, 1 / 5] 0 := by
  intro j _
  fin_cases j <;> norm_num [Int.fract]

/-- The window wraps around `1`: an arc starting at `1/20` closes the gap after `9/10`. -/
example : ¬ IsGapAfter (1 / 4) Finset.univ ![9 / 10, 1 / 20] 0 := by
  intro h
  have := h 1 (Finset.mem_univ _)
  norm_num [Int.fract] at this

/-- Only present arcs close a gap: without arc `1`, arc `0` is followed by a gap. -/
example :
    IsGapAfter (1 / 4) {0} ![0, 1 / 5] 0 ∧ ¬ IsGapAfter (1 / 4) Finset.univ ![0, 1 / 5] 0 := by
  refine ⟨fun j hj => ?_, fun h => ?_⟩
  · rw [Finset.mem_singleton] at hj
    subst hj
    norm_num [Int.fract]
  · have := h 1 (Finset.mem_univ _)
    norm_num [Int.fract] at this

/-- The point `1/4` lies on arc `0`, whose closed arc ends there. -/
example : IsCovered (1 / 4) Finset.univ x3 (1 / 4) :=
  ⟨0, Finset.mem_univ _, by norm_num [x3, Int.fract]⟩

/-- The point `9/10` lies on no arc. -/
example : ¬ IsCovered (1 / 4) Finset.univ x3 (9 / 10) := by
  rintro ⟨i, -, hi⟩
  fin_cases i <;> norm_num [x3, Int.fract] at hi

/-- The closed arc contains its starting point: the point `0` lies on arc `0`. -/
example : IsCovered (1 / 4) Finset.univ x3 0 :=
  ⟨0, Finset.mem_univ _, by norm_num [x3]⟩

/-- Points are taken modulo `1`: `11/10` lies on arc `0`. -/
example : IsCovered (1 / 4) Finset.univ x3 (11 / 10) :=
  ⟨0, Finset.mem_univ _, by norm_num [x3, Int.fract]⟩

/-- Only present arcs cover: without arc `0`, the point `1/10` lies on no arc. -/
example : ¬ IsCovered (1 / 4) {1, 2} x3 (1 / 10) := by
  rintro ⟨i, hi, hcov⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num [x3, Int.fract] at hcov

/-- The three test arcs of length `1/4` do not cover the circle. -/
example : ¬ CoversCircle (1 / 4) Finset.univ x3 := by
  intro h
  obtain ⟨i, -, hi⟩ := h (9 / 10)
  fin_cases i <;> norm_num [x3, Int.fract] at hi

/-- Arcs of length `2/5` starting at `0`, `1/3` and `2/3` cover the circle. -/
example : CoversCircle (2 / 5) Finset.univ ![0, 1 / 3, 2 / 3] := by
  intro y
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  have key : ∀ c : ℝ, 0 ≤ Int.fract y - c → Int.fract y - c < 1 →
      Int.fract (y - c) = Int.fract y - c := by
    intro c hc0 hc1
    rw [← Int.fract_fract_sub, Int.fract_eq_self.2 ⟨hc0, hc1⟩]
  by_cases ha : Int.fract y < 1 / 3
  · exact ⟨0, Finset.mem_univ _, by simp only [Matrix.cons_val_zero, sub_zero]; linarith⟩
  by_cases hb : Int.fract y < 2 / 3
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [key _ (by linarith) (by linarith)]
    linarith
  · refine ⟨2, Finset.mem_univ _, ?_⟩
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [key _ (by linarith) (by linarith)]
    linarith

/-- The uniform starting points give the box `[0, 1/2) × [0, 1/3)` probability `1/6`. -/
example : (startLaw (Fin 2)).real (Set.univ.pi fun i => Iio (![1 / 2, 1 / 3] i)) = 1 / 6 := by
  rw [measureReal_def, startLaw, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ico_zero_one (by norm_num), Iio_inter_Ico_zero_one (by norm_num), Real.volume_Ico,
    Real.volume_Ico]
  norm_num

/-- The starting points lie in `[0, 1)`: the set `[1/2, ∞)` has probability `1/2`. -/
example : (startLaw (Fin 1)).real (Set.univ.pi fun _ => Ici (1 / 2)) = 1 / 2 := by
  rw [measureReal_def, startLaw, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_one,
    Measure.restrict_apply measurableSet_Ici, Ici_inter_Ico_zero_one (by norm_num),
    Real.volume_Ico]
  norm_num

/-- Stevens' theorem for two arcs of length `1/3`: both are followed by a gap with probability
`1/3`. -/
example : (startLaw (Fin 2)).real {x | gapCount (1 / 3) x = 2} = 1 / 3 := by
  rw [measureReal_gapCount_eq (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Stevens' theorem for two arcs of length `1/3`: exactly one of them is followed by a gap with
probability `2/3`. -/
example : (startLaw (Fin 2)).real {x | gapCount (1 / 3) x = 1} = 2 / 3 := by
  rw [measureReal_gapCount_eq (by norm_num) (by norm_num) (by norm_num)]
  norm_num [show Finset.Icc 1 2 = {1, 2} by decide]

/-- One specified arc of length `1/4` among three is followed by a gap with probability
`(3/4)^2`. -/
example : startLaw (Fin 3) {x | ∀ i ∈ ({0} : Finset (Fin 3)), IsGapAfter (1 / 4)
    Finset.univ x i} = ENNReal.ofReal (3 / 4) ^ 2 := by
  rw [startLaw_setOf_forall_isGapAfter (by norm_num) (Finset.subset_univ _)]
  norm_num

/-- Two specified arcs of length `1/4` among three are both followed by a gap with probability
`(1/2)^2`. -/
example : startLaw (Fin 3) {x | ∀ i ∈ ({0, 1} : Finset (Fin 3)), IsGapAfter (1 / 4)
    Finset.univ x i} = ENNReal.ofReal (1 / 2) ^ 2 := by
  rw [startLaw_setOf_forall_isGapAfter (by norm_num) (Finset.subset_univ _)]
  norm_num

/-- Complete coverage for two arcs of length `1/3` is impossible: the formula gives `0`. -/
example : (startLaw (Fin 2)).real {x | CoversCircle (1 / 3) Finset.univ x} = 0 := by
  rw [measureReal_coversCircle_eq (by norm_num) (by norm_num) (by norm_num)]
  norm_num [show Finset.Icc 0 2 = {0, 1, 2} by decide]

end MathlibExtTest.Probability.RandomCircleArcs

end
