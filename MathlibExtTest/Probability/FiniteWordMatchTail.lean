/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteWordMatchTail
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory unitInterval
open WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

private abbrev Coord := ℕ ⊕ ℕ
private abbrev Coins := Coord → Bool

private noncomputable def fair : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def coin : Measure Bool := bernoulliMeasure true false fair
private instance : IsProbabilityMeasure coin := inferInstanceAs
  (IsProbabilityMeasure (bernoulliMeasure true false fair))

private noncomputable def P : Measure Coins := Measure.infinitePi (fun _ : Coord => coin)
private instance : IsProbabilityMeasure P := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : Coord => coin)))

-- The unused index-zero symbols deliberately disagree.
private def letters : Coord → Coins → Bool
  | Sum.inl 0, _ => false
  | Sum.inr 0, _ => true
  | Sum.inl (n + 1), ω => ω (Sum.inl n)
  | Sum.inr (n + 1), ω => ω (Sum.inr n)

private theorem letters_succ (a : Coord) :
    letters (Sum.map Nat.succ Nat.succ a) = fun ω => ω a := by
  cases a <;> rfl

private theorem iid : IIDLetters P letters where
  measurable a := by rw [letters_succ]; exact measurable_pi_apply a
  indep := by
    simp only [letters_succ]
    exact iIndepFun_infinitePi (X := fun (_ : Coord) (x : Bool) => x) (fun _ => measurable_id)
  identDistrib a := by
    rw [letters_succ]
    change IdentDistrib (fun ω : Coins => ω a) (fun ω : Coins => ω (Sum.inl 0)) P P
    refine ⟨(measurable_pi_apply a).aemeasurable, (measurable_pi_apply _).aemeasurable, ?_⟩
    simp only [P, Measure.infinitePi_map_eval]

private theorem matchProb_fair : matchProb P letters = 1 / 2 := by
  let pair (ω : Coins) := (ω (Sum.inl 0), ω (Sum.inr 0))
  let diag : Set (Bool × Bool) := {z | z.1 = z.2}
  have hm : Measurable pair := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hd : MeasurableSet diag := (Set.to_countable diag).measurableSet
  have hmap : Measure.map pair P = coin.prod coin :=
    Measure.infinitePi_map_eval_prod (P := fun _ : Coord => coin) Sum.inl_ne_inr
  have hdiag : diag = ({false} : Set Bool) ×ˢ ({false} : Set Bool) ∪
      ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> simp [diag]
  have hfalse : coin.real {false} = 1 / 2 := by
    rw [coin, bernoulliMeasure_real_apply_of_notMem_of_mem fair (MeasurableSet.singleton _)
      (by simp) (by simp)]
    norm_num [fair]
  have htrue : coin.real {true} = 1 / 2 := by
    rw [coin, bernoulliMeasure_real_apply_of_mem_of_notMem fair (MeasurableSet.singleton _)
      (by simp) (by simp)]
    rfl
  have hrect (x : Bool) : (coin.prod coin).real ({x} ×ˢ {x}) = coin.real {x} ^ 2 := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, pow_two]
    rfl
  change (P (pair ⁻¹' diag)).toReal = _
  rw [← Measure.map_apply hm hd, hmap]
  change (coin.prod coin).real diag = _
  rw [hdiag, measureReal_union, hrect, hrect, hfalse, htrue]
  · norm_num
  · exact Set.disjoint_left.mpr (by simp)
  · exact (MeasurableSet.singleton _).prod (MeasurableSet.singleton _)

private theorem one_le_M (ω : Coins) : 1 ≤ M letters 1 ω ↔ ω (Sum.inl 0) = ω (Sum.inr 0) := by
  let X (i : ℕ) := letters (Sum.inl i) ω
  let Y (j : ℕ) := letters (Sum.inr j) ω
  let s : Set ℕ := {m | ∃ i j, i + m ≤ 1 ∧ j + m ≤ 1 ∧ MatchAt X Y i j m}
  have hbound : BddAbove s := ⟨1, fun m ⟨i, _, hi, _, _⟩ => by omega⟩
  change 1 ≤ sSup s ↔ _
  constructor
  · intro h
    have hzero : 0 ∈ s := ⟨0, 0, by decide, by decide, fun k hk hk' => by omega⟩
    obtain ⟨i, j, hi, hj, heq⟩ := Nat.sSup_mem ⟨0, hzero⟩ hbound
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    simpa [X, Y, hi0, hj0, letters] using heq 1 (by decide) h
  · intro h
    refine le_csSup hbound ⟨0, 0, by decide, by decide, ?_⟩
    intro k hk hkm
    have hk1 : k = 1 := by omega
    simpa [X, Y, hk1, letters] using h

-- At n = b = 1 the theorem applies and its bound is attained with probability 1/2.
example : P.real {ω | (1 : ℝ) ≤ (M letters 1 ω : ℝ) - 2 * Real.logb (matchProb P letters)⁻¹ 1} =
    matchProb P letters ^ (1 : ℝ) ∧ matchProb P letters ^ (1 : ℝ) = 1 / 2 := by
  have hp₀ : 0 < matchProb P letters := by rw [matchProb_fair]; norm_num
  have hp₁ : matchProb P letters < 1 := by rw [matchProb_fair]; norm_num
  constructor
  · refine le_antisymm ?_ ?_
    · simpa only [Nat.cast_one] using
        prob_longestMatch_sub_ge_le P letters iid hp₀ hp₁ 1 1 (by decide)
    · have hevent :
          {ω | (1 : ℝ) ≤ (M letters 1 ω : ℝ) - 2 * Real.logb (matchProb P letters)⁻¹ 1} =
            {ω | letters (Sum.inl 1) ω = letters (Sum.inr 1) ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Real.logb_one, mul_zero, sub_zero]
          exact_mod_cast one_le_M ω
      rw [hevent, Real.rpow_one]
      exact le_rfl
  · rw [Real.rpow_one, matchProb_fair]

-- At n = 1 and b = 0 the nonpositive-threshold event is the entire space.
example : P.real {ω | (0 : ℝ) ≤ (M letters 1 ω : ℝ) - 2 * Real.logb (matchProb P letters)⁻¹ 1} = 1 := by
  have hevent : {ω | (0 : ℝ) ≤ (M letters 1 ω : ℝ) - 2 * Real.logb (matchProb P letters)⁻¹ 1} =
      Set.univ := by
    ext ω
    simp
  rw [hevent]
  simp [Measure.real]
