/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.NormNum

/-! Regression tests for ordinal preferences and rules on the interval `[-1, 1]`. -/

namespace MathlibExtTest.GameTheory.SocialChoice.OrdinalSinglePeaked

open MathlibExt.GameTheory.SocialChoice

private abbrev Interval := Set.Icc (-1 : ℝ) 1

private def left : Interval := ⟨-1, by constructor <;> norm_num⟩
private def middle : Interval := ⟨0, by constructor <;> norm_num⟩
private def right : Interval := ⟨1, by constructor <;> norm_num⟩

private theorem right_ne_middle : right ≠ middle := by
  intro h
  have hval : (1 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at hval

private def distanceProfile (p : Interval) : SinglePeakedProfile Unit Interval where
  utility := fun _ x => -|(x : ℝ) - p|
  peak := fun _ => p
  lt_of_lt_of_le_peak _ x y hxy hyp := by
    change (x : ℝ) < (y : ℝ) at hxy
    change (y : ℝ) ≤ (p : ℝ) at hyp
    rw [abs_sub_comm (x : ℝ), abs_sub_comm (y : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (hxy.le.trans hyp)), abs_of_nonneg (sub_nonneg.mpr hyp)]
    exact neg_lt_neg (sub_lt_sub_left hxy _)
  lt_of_peak_le_of_lt _ x y hpx hxy := by
    change (p : ℝ) ≤ (x : ℝ) at hpx
    change (x : ℝ) < (y : ℝ) at hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (hpx.trans hxy.le)), abs_of_nonneg (sub_nonneg.mpr hpx)]
    exact neg_lt_neg (sub_lt_sub_right hxy _)

private def distancePreference (p : Interval) : OrdinalSinglePeaked (-1) 1 :=
  (distanceProfile p).toOrdinalSinglePeaked ()

-- The endpoints tie when the peak is at zero; neither ties with zero.
example : (distancePreference middle).order.le left right ∧
    (distancePreference middle).order.le right left := by
  rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg,
    SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg]
  norm_num [distanceProfile, left, middle, right]

example : (distancePreference middle).order.lt left middle ∧
    (distancePreference middle).order.lt right middle := by
  rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos,
    SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
  norm_num [distanceProfile, left, middle, right]

-- A tie between the left endpoint and a peak at zero is not allowed.
example : ¬ ∃ P : OrdinalSinglePeaked (-1) 1, P.peak = middle ∧ P.order.le middle left := by
  rintro ⟨P, hp, hflat⟩
  have h : left < middle := by
    change (-1 : ℝ) < 0
    norm_num
  have hs := P.lt_of_lt_of_le_peak h (by rw [hp])
  exact ((P.order.lt_iff_le_not_ge _ _).mp hs).2 hflat

private def peakRule : OrdinalSinglePeaked.Rule Unit (-1) 1 := fun P => (P ()).peak

example : peakRule.IsUnanimous := by
  intro P p h
  exact h ()

-- A client can use `lt_peak` to verify strategy-proofness for the report-your-peak rule.
example : peakRule.IsStrategyProof := by
  intro P i Q _ himprove
  cases i
  have himprove' := ((P ()).order.lt_iff_le_not_ge _ _).mp himprove
  by_cases h : (Q ()).peak = (P ()).peak
  · apply himprove'.2
    change (P ()).order.le (Q ()).peak (P ()).peak
    rw [h]
    exact (P ()).order.le_refl _
  · exact himprove'.2 (((P ()).order.lt_iff_le_not_ge _ _).mp ((P ()).lt_peak h)).1

example : peakRule.IsParetoOptimal := by
  intro P
  rintro ⟨y, _, i, himprove⟩
  cases i
  have hle : (P ()).order.le y (P ()).peak := by
    rcases lt_trichotomy y (P ()).peak with h | rfl | h
    · exact ((P ()).order.lt_iff_le_not_ge _ _).mp
        ((P ()).lt_of_lt_of_le_peak h le_rfl) |>.1
    · exact (P ()).order.le_refl _
    · exact ((P ()).order.lt_iff_le_not_ge _ _).mp
        ((P ()).lt_of_peak_le_of_lt le_rfl h) |>.1
  exact (((P ()).order.lt_iff_le_not_ge _ _).mp himprove).2 hle

open Classical in
private noncomputable def reversedRule : OrdinalSinglePeaked.Rule Unit (-1) 1 := fun P =>
  if (P ()).order.lt right middle then right else middle

-- Misreporting a right-end peak with true peak at zero improves the outcome.
example : ¬ reversedRule.IsStrategyProof := by
  intro h
  let P : Unit → OrdinalSinglePeaked (-1) 1 := fun _ => distancePreference middle
  let Q : Unit → OrdinalSinglePeaked (-1) 1 := fun _ => distancePreference right
  have hoff : Set.EqOn P Q {()}ᶜ := by
    intro j hj
    cases j
    exact (hj (Set.mem_singleton ())).elim
  have htrue : (P ()).order.lt right middle := by
    change (distancePreference middle).order.lt right middle
    rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
    norm_num [distanceProfile, middle, right]
  have hfalse : ¬ (Q ()).order.lt right middle := by
    change ¬ (distancePreference right).order.lt right middle
    rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
    norm_num [distanceProfile, middle, right]
  have hP : reversedRule P = right := ite_eq_left htrue
  have hQ : reversedRule Q = middle := ite_eq_right hfalse
  apply h P () Q hoff
  rw [hP, hQ]
  exact htrue

private def splitProfile (i : Fin 2) : OrdinalSinglePeaked (-1) 1 :=
  if i = 0 then distancePreference middle else distancePreference right

-- Only the second voter strictly prefers the right endpoint, but that suffices for a Pareto gain.
example : ¬ OrdinalSinglePeaked.Rule.IsParetoOptimal (V := Fin 2) (fun _ => left) := by
  intro h
  refine h splitProfile ⟨right, ?_, ⟨1, ?_⟩⟩
  · intro i
    change (splitProfile i).order.le left right
    by_cases hi : i = 0
    · rw [splitProfile, ite_eq_left hi, distancePreference,
        SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg]
      norm_num [distanceProfile, left, middle, right]
    · rw [splitProfile, ite_eq_right hi, distancePreference,
        SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg]
      norm_num [distanceProfile, left, right]
  · change (splitProfile 1).order.lt left right
    rw [splitProfile, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), distancePreference,
      SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
    norm_num [distanceProfile, left, right]

example (f : OrdinalSinglePeaked.Rule Empty (-1) 1) : f.IsStrategyProof ∧ f.IsParetoOptimal := by
  refine ⟨?_, ?_⟩
  · intro _ i
    exact i.elim
  · intro _
    rintro ⟨_, _, i, _⟩
    exact i.elim

example : ¬ OrdinalSinglePeaked.Rule.IsUnanimous (V := Empty) (fun _ => right) := by
  intro h
  exact right_ne_middle (h (fun i => i.elim) middle (fun i => i.elim))

example : Nonempty (OrdinalSinglePeaked 0 0) := by
  let p : Set.Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
  refine ⟨⟨inferInstance, ⟨le_total⟩, p, ?_, ?_⟩⟩
  · intro x y h _
    exact h
  · intro x y _ h
    have hxy : x = y := Subtype.ext (Set.subsingleton_Icc_of_ge le_rfl x.property y.property)
    exact (h.ne hxy).elim

example : ¬ Nonempty (OrdinalSinglePeaked 1 0) := by
  rintro ⟨P⟩
  have h : (1 : ℝ) ≤ 0 := P.peak.property.1.trans P.peak.property.2
  norm_num at h

end MathlibExtTest.GameTheory.SocialChoice.OrdinalSinglePeaked
