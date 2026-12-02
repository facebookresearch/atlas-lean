/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.LuckyCarsDecreasing

/-! # Two-car checks for the mean in weakly decreasing parking functions -/

open MetaMathlibExt MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

private abbrev same : Fin 2 → Fin 2 := ![0, 0]
private abbrev distinct : Fin 2 → Fin 2 := ![1, 0]

private lemma same_parks : IsParkingFunction 2 same := by
  rw [isParkingFunction_iff_card_filter_ge]
  intro j
  fin_cases j <;> decide

private lemma distinct_parks : IsParkingFunction 2 distinct := by
  rw [isParkingFunction_iff_card_filter_ge]
  intro j
  fin_cases j <;> decide

private lemma same_dec : Antitone same := by
  intro i j _
  fin_cases i <;> fin_cases j <;> decide

private lemma distinct_dec : Antitone distinct := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | decide
    | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)

-- Cars with the same preference cannot both get it, but the preference is lucky.
private lemma same_luckyCount : luckyCount same = 1 := by
  obtain ⟨i, _, hi⟩ := exists_lucky_of_preferred same_dec (j := 0) ⟨0, by decide⟩
  have hi' := (isLuckyCar_iff_parkSpots_eq _ _).1 hi
  rw [luckyCount_eq_card_filter]
  apply Finset.card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    apply parkSpots_injective_of_antitone same_parks same_dec
    have h (k : Fin 2) : same k = 0 := by fin_cases k <;> decide
    rw [hj, hi', h j, h i]
  · rintro rfl
    exact hi'

-- If the preferences differ, each preferred spot is lucky for its unique car.
private lemma distinct_luckyCount : luckyCount distinct = 2 := by
  have hinj : Function.Injective distinct := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
      | exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h)
  have hl (i : Fin 2) : parkSpots distinct i = distinct i := by
    obtain ⟨j, hj, hl⟩ := exists_lucky_of_preferred distinct_dec ⟨i, rfl⟩
    exact (isLuckyCar_iff_parkSpots_eq _ _).1 (hinj hj ▸ hl)
  rw [luckyCount_eq_card_filter]
  simp [hl]

private lemma decreasing_two :
    Finset.univ.filter (fun f : Fin 2 → Fin 2 => IsParkingFunction 2 f ∧ Antitone f) =
      {same, distinct} := by
  classical
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hd⟩
    have h := (isParkingFunction_iff_card_filter_le 2 f).mp hp 0
    have hpos : 0 < (Finset.univ.filter (fun i : Fin 2 => f i ≤ 0)).card := by simpa using h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hj0 : f j = 0 := le_antisymm (Finset.mem_filter.mp hj).2 (Fin.zero_le _)
    have hlast : f 1 = 0 := le_antisymm
      ((hd (show j ≤ 1 by exact Fin.le_last j)).trans hj0.le) (Fin.zero_le _)
    have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hcases (f 0) with h0 | h0
    · left
      funext i
      fin_cases i
      · exact h0
      · exact hlast
    · right
      funext i
      fin_cases i
      · exact h0
      · exact hlast
  · rintro (rfl | rfl)
    · exact ⟨same_parks, same_dec⟩
    · exact ⟨distinct_parks, distinct_dec⟩

-- Independently enumerate the two words and average their one and two lucky cars.
example :
    ((∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin 2 =>
        IsParkingFunction 2 f ∧ Antitone f), (luckyCount f : ℚ)) / (catalan 2 : ℚ)) =
      ((2 : ℚ) + 1) / 2 := by
  classical
  have hne : same ≠ distinct := by
    intro h
    have h0 := congrFun h 0
    exact (by decide : same 0 ≠ distinct 0) h0
  rw [decreasing_two, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  norm_num [same_luckyCount, distinct_luckyCount, catalan_two]

example :
    ((∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin 2 =>
        IsParkingFunction 2 f ∧ Antitone f), (luckyCount f : ℚ)) / (catalan 2 : ℚ)) =
      ((2 : ℚ) + 1) / 2 :=
  expected_lucky_dec 2 (by decide)
