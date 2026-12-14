/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OrdinalSinglePeakedRule
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! Tests for single-peaked rules and their properties on the interval `[-1, 1]`,
using the characterization theorem on a two-voter dictator rule. -/

namespace MathlibExtTest.GameTheory.OrdinalSinglePeakedRule

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule
open MetaMathlibExt

private abbrev Interval := Set.Icc (-1 : ℝ) 1

private def left : Interval := ⟨-1, by constructor <;> norm_num⟩
private def middle : Interval := ⟨0, by constructor <;> norm_num⟩
private def right : Interval := ⟨1, by constructor <;> norm_num⟩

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

private def voterZeroPeak (P : Fin 2 → OrdinalSinglePeaked (-1) 1) : Interval :=
  (P 0).peak

private def splitProfile : Fin 2 → OrdinalSinglePeaked (-1) 1 :=
  fun i => if i = 0 then distancePreference middle else distancePreference right

private theorem dictChar :
    (∀ (P : OrdinalSinglePeaked (-1) 1) (x : Interval),
      (∀ y : Interval, P.order.le y x) ↔ x = P.peak) ∧
    (IsStrategyProof voterZeroPeak ↔
      ∀ (P Q : Fin 2 → OrdinalSinglePeaked (-1) 1) (i : Fin 2),
        Set.EqOn P Q {i}ᶜ → ¬ (P i).order.lt (voterZeroPeak P) (voterZeroPeak Q)) ∧
    (IsUnanimous voterZeroPeak ↔
      ∀ (P : Fin 2 → OrdinalSinglePeaked (-1) 1) (p : Interval),
        (∀ i : Fin 2, (P i).peak = p) → voterZeroPeak P = p) ∧
    (IsParetoOptimal voterZeroPeak ↔
      ∀ P : Fin 2 → OrdinalSinglePeaked (-1) 1,
        ¬ ∃ y : Interval, (∀ i : Fin 2, (P i).order.le (voterZeroPeak P) y) ∧
          ∃ i : Fin 2, (P i).order.lt (voterZeroPeak P) y) :=
  ordinalSinglePeaked_rule_characterization voterZeroPeak

-- The peak is weakly preferred to every alternative.
example : ∀ y : Interval, (distancePreference middle).order.le y middle :=
  (dictChar.1 (distancePreference middle) middle).mpr rfl

-- A universally weakly preferred alternative is the peak.
example (x : Interval) (h : ∀ y : Interval, (distancePreference middle).order.le y x) :
    x = middle :=
  (dictChar.1 (distancePreference middle) x).mp h

-- The left endpoint is not universally weakly preferred under a middle peak.
example : ¬ ∀ y : Interval, (distancePreference middle).order.le y left := by
  intro h
  have hx := (dictChar.1 (distancePreference middle) left).mp h
  have hval : (-1 : ℝ) = 0 := congrArg Subtype.val hx
  norm_num at hval

-- The dictator rule is strategy-proof: only voter 0 moves the outcome, to their peak.
private theorem voterZeroPeak_strategyProof : IsStrategyProof voterZeroPeak := by
  apply dictChar.2.1.mpr
  intro P Q i hPQ
  by_cases hi : i = 0
  · subst hi
    intro hlt
    exact (((P 0).order.lt_iff_le_not_ge _ _).mp hlt).2
      ((dictChar.1 (P 0) (P 0).peak).mpr rfl (voterZeroPeak Q))
  · have h0 : (0 : Fin 2) ∈ ({i}ᶜ : Set (Fin 2)) :=
      Set.mem_compl_singleton_iff.mpr (Ne.symm hi)
    have hQQ : voterZeroPeak P = voterZeroPeak Q :=
      congrArg OrdinalSinglePeaked.peak (hPQ h0)
    rw [hQQ]
    intro hlt
    exact (((P i).order.lt_iff_le_not_ge _ _).mp hlt).2 ((P i).order.le_refl _)

-- Voter 0 reporting a right peak while truly peaking in the middle is not an improvement.
example : ¬ (splitProfile 0).order.lt (voterZeroPeak splitProfile)
    (voterZeroPeak (Function.update splitProfile 0 (distancePreference right))) := by
  apply dictChar.2.1.mp voterZeroPeak_strategyProof
  intro j hj
  exact (Function.update_of_ne (Set.mem_compl_singleton_iff.mp hj) _ _).symm

-- The dictator rule is unanimous: a common peak is voter 0's peak.
private theorem voterZeroPeak_unanimous : IsUnanimous voterZeroPeak := by
  apply dictChar.2.2.1.mpr
  intro P p h
  exact h 0

-- A constant middle-peak profile maps to the middle.
example : voterZeroPeak (fun _ => distancePreference middle) = middle :=
  dictChar.2.2.1.mp voterZeroPeak_unanimous _ _ fun _ => rfl

-- The dictator rule is Pareto optimal: voter 0 strictly prefers their peak to any
-- other outcome, so no alternative is weakly preferred by everyone.
private theorem voterZeroPeak_pareto : IsParetoOptimal voterZeroPeak := by
  apply dictChar.2.2.2.mpr
  intro P
  rintro ⟨y, hweak, i, hlt⟩
  rcases eq_or_ne y (voterZeroPeak P) with rfl | hy
  · exact (((P i).order.lt_iff_le_not_ge _ _).mp hlt).2 ((P i).order.le_refl _)
  · have h0 : (P 0).order.lt y (voterZeroPeak P) := (P 0).lt_peak hy
    exact (((P 0).order.lt_iff_le_not_ge _ _).mp h0).2 (hweak 0)

-- No alternative Pareto-improves on the dictator outcome at the split profile.
example : ¬ ∃ y : Interval,
    (∀ i, (splitProfile i).order.le (voterZeroPeak splitProfile) y) ∧
      ∃ i, (splitProfile i).order.lt (voterZeroPeak splitProfile) y :=
  dictChar.2.2.2.mp voterZeroPeak_pareto splitProfile

end MathlibExtTest.GameTheory.OrdinalSinglePeakedRule
