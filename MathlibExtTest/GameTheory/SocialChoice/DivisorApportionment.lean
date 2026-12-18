/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.DivisorApportionment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for divisor apportionment

* Standard rounding, with signposts `s(n) = n - 1/2`, is a pervious signpost sequence; its rounding
  rule sends `1/2` to `{0, 1}` and `1` to `{1}`.
* Gaffke and Pukelsheim's example from the German Bundestag: with the weights
  `(234, 193, 48, 44)`, standard rounding and the multiplier `13/519`, the seat vector
  `(6, 5, 1, 1)` lies in the apportionment set `A_v(13)`; it is feasible and satisfies the max–min
  inequality.
* With rounding down, `s(n) = n`, the goal function of the seat vector `(2, 1)` for the weights
  `(1, 2)` is `1`.
* A sequence with `s(1) = 1` (an upper bound) and `s(2) = 1` (a lower bound) is not a signpost
  sequence, and its rounding rule sends `1` to three values.
* Optimality: the Bundestag committee minimizes the goal function over the feasible seat vectors;
  with rounding up, an impervious signpost sequence, the weights `(2, 0, 1)` and the house size
  `2`, the apportionment set is nonempty.
* Ties: two parties of equal weight sharing one seat under standard rounding have the two
  apportionments `(1, 0)` and `(0, 1)`, so the max–min inequality for `(1, 0)` holds with equality.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.DivisorApportionment

open MathlibExt.GameTheory.SocialChoice.DivisorApportionment

/-- Standard rounding (Webster, Sainte-Laguë): `s(n) = n - 1/2` for `n ≥ 1`. -/
noncomputable def webster (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ) - 1 / 2

theorem webster_of_ne_zero {n : ℕ} (hn : n ≠ 0) : webster n = (n : ℝ) - 1 / 2 := by
  simp [webster, hn]

theorem webster_isSignpostSeq : IsSignpostSeq webster where
  zero := by simp [webster]
  mem n hn := by
    rw [webster_of_ne_zero (by omega)]
    constructor <;> linarith
  not_upper_and_lower := by
    rintro ⟨n, m, hn, -, hsn, -⟩
    rw [webster_of_ne_zero (by omega)] at hsn
    linarith

example : 0 < webster 1 := by norm_num [webster]

example : roundingRule webster (1 / 2) = {0, 1} := by
  ext n
  simp only [roundingRule, show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, -⟩
    by_contra hn
    push Not at hn
    rw [webster_of_ne_zero hn.1] at h1
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  · rintro (rfl | rfl) <;> norm_num [webster]

example : roundingRule webster 1 = {1} := by
  ext n
  simp only [roundingRule, one_ne_zero, ↓reduceIte]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases n with _ | _ | n
    · rw [webster_of_ne_zero (by omega)] at h2
      norm_num at h2
    · rfl
    · rw [webster_of_ne_zero (by omega)] at h1
      push_cast at h1
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · rintro rfl
    norm_num [webster]

example : ∃ n : ℕ, roundingRule webster (7 / 3) = {n} ∨ roundingRule webster (7 / 3) = {n, n + 1} :=
  webster_isSignpostSeq.roundingRule_eq (by norm_num)

/-- The Bundestag example: four factions of sizes `234 : 193 : 48 : 44`. -/
noncomputable def bundestag : Fin 4 → ℝ := ![234, 193, 48, 44]

/-- The committee of `13` seats apportioned `6 : 5 : 1 : 1`. -/
def committee : Fin 4 → ℕ := ![6, 5, 1, 1]

example : committee ∈ apportionmentSet webster bundestag 13 := by
  refine ⟨by decide, 13 / 519, by norm_num, fun j => ?_⟩
  fin_cases j <;>
    norm_num [roundingRule, webster, bundestag, committee]

example : IsFeasible webster bundestag 13 committee := by
  refine ⟨by decide, ?_⟩
  have : 0 < webster 1 := by norm_num [webster]
  simp only [this, ↓reduceIte]
  intro j _
  fin_cases j <;> norm_num [bundestag]

example : MaxMinIneq webster bundestag committee := by
  intro j k _ _
  fin_cases j <;> fin_cases k <;>
    norm_num [webster, bundestag, committee]

example : goalFunction (fun n => (n : ℝ)) ![1, 2] ![2, 1] = 1 := by
  have hc : ((Finset.range 2).filter (fun x => 0 < x)).card = 1 := by decide
  norm_num [goalFunction, Finset.prod_filter, Fin.prod_univ_two, Finset.prod_range_succ, hc]

/-- A sequence with `s(1) = 1` and `s(2) = 1`, which the definition of signpost sequences excludes.
-/
noncomputable def tied (n : ℕ) : ℝ := if n = 0 then 0 else if n ≤ 2 then 1 else (n : ℝ) - 1 / 2

example : ¬ IsSignpostSeq tied := fun h =>
  h.not_upper_and_lower ⟨1, 2, le_rfl, le_rfl, by norm_num [tied], by norm_num [tied]⟩

example : roundingRule tied 1 = {0, 1, 2} := by
  ext n
  simp only [roundingRule, one_ne_zero, ↓reduceIte]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, -⟩
    by_contra hn
    push Not at hn
    have hn3 : 3 ≤ n := by omega
    have e : tied n = (n : ℝ) - 1 / 2 := by
      simp [tied, show n ≠ 0 by omega, show ¬ n ≤ 2 by omega]
    rw [e] at h1
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  · rintro (rfl | rfl | rfl) <;> norm_num [tied]

/-! ### Optimality of divisor apportionments -/

private theorem committee_isFeasible : IsFeasible webster bundestag 13 committee := by
  refine ⟨by decide, ?_⟩
  have : 0 < webster 1 := by norm_num [webster]
  simp only [this, ↓reduceIte]
  intro j _
  fin_cases j <;> norm_num [bundestag]

private theorem bundestag_nonneg : ∀ j, 0 ≤ bundestag j := by
  intro j
  fin_cases j <;> norm_num [bundestag]

private theorem bundestag_ne_zero : bundestag ≠ 0 := fun h => by
  have := congrFun h 0
  norm_num [bundestag] at this

private theorem webster_one_ne_zero : webster 1 ≠ 0 := by norm_num [webster]

/-- With standard rounding, the Bundestag committee `(6, 5, 1, 1)` minimizes the goal function over
the feasible seat vectors, by the max–min inequality and the optimality theorem. -/
example : ∀ y, IsFeasible webster bundestag 13 y →
    goalFunction webster bundestag committee ≤ goalFunction webster bundestag y := by
  have hopt := apportionmentSet_optimality webster_isSignpostSeq bundestag_nonneg bundestag_ne_zero
    (h := 13) (fun h1 => absurd h1 webster_one_ne_zero)
  refine ((hopt.1 committee committee_isFeasible).2).1 ?_
  intro j k _ _
  fin_cases j <;> fin_cases k <;> norm_num [webster, bundestag, committee]

/-- Rounding up (Adams): `s(n) = n - 1` for `n ≥ 1`, an impervious signpost sequence. -/
noncomputable def adams (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ) - 1

theorem adams_isSignpostSeq : IsSignpostSeq adams where
  zero := by simp [adams]
  mem n hn := by
    simp only [adams, show n ≠ 0 by omega, ↓reduceIte]
    constructor <;> linarith
  not_upper_and_lower := by
    rintro ⟨n, m, hn, -, hsn, -⟩
    simp only [adams, show n ≠ 0 by omega, ↓reduceIte] at hsn
    linarith

/-- Rounding up with weights `(2, 0, 1)` and house size `2`, the number of parties of positive
weight: the house size assumption holds, so the apportionment set is nonempty. -/
example : (apportionmentSet adams ![2, 0, 1] 2).Nonempty := by
  refine (apportionmentSet_optimality adams_isSignpostSeq (fun j => ?_) (fun h => ?_)
    fun _ => ?_).2.2
  · fin_cases j <;> norm_num
  · have := congrFun h 0
    norm_num at this
  · have hS : (Finset.univ.filter fun j : Fin 3 => (0 : ℝ) < ![2, 0, 1] j) = {0, 2} := by
      ext j
      fin_cases j <;> norm_num
    rw [hS]
    decide

/-- Two parties of equal weight share one seat under standard rounding: `(1, 0)` and `(0, 1)` both
lie in the apportionment set, with the multiplier `1/2`. -/
private theorem tie_mem (x : Fin 2 → ℕ) (hx : x = ![1, 0] ∨ x = ![0, 1]) :
    x ∈ apportionmentSet webster ![1, 1] 1 := by
  rcases hx with rfl | rfl <;>
  · refine ⟨by decide, 1 / 2, by norm_num, fun j => ?_⟩
    fin_cases j <;> norm_num [roundingRule, webster]

/-- Since `(1, 0)` is not the only apportionment, its max–min inequality holds with equality. -/
example : sSup ((fun j => webster (![1, 0] j) / (![1, 1] : Fin 2 → ℝ) j) ''
      {j | 0 < (![1, 1] : Fin 2 → ℝ) j}) =
    sInf ((fun j => webster (![1, 0] j + 1) / (![1, 1] : Fin 2 → ℝ) j) ''
      {j | 0 < (![1, 1] : Fin 2 → ℝ) j}) := by
  refine (exists_ne_mem_apportionmentSet_iff webster_isSignpostSeq (fun j => ?_) (fun h => ?_)
    (fun h1 => absurd h1 webster_one_ne_zero) (tie_mem _ (Or.inl rfl))).1
    ⟨![0, 1], tie_mem _ (Or.inr rfl), by decide⟩
  · fin_cases j <;> norm_num
  · have := congrFun h 0
    norm_num at this

end MathlibExtTest.GameTheory.SocialChoice.DivisorApportionment
