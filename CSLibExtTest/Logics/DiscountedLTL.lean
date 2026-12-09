/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.DiscountedLTL
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Linter.Style -- shake: keep

namespace Cslib.LTL.Discounted.Tests

open Classical

private def D : Set Discount := ∅
private def word : ωSequence (Set Unit) := ⟨fun n => {p | n = 1 ∧ p = ()}⟩
private noncomputable def half : unitInterval := ⟨(1 : ℝ) / 2, by norm_num⟩
private noncomputable def w (n : ℕ) : unitInterval := if n = 0 then half else 1
private def middle : Set.Icc (0 : ℚ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
private def belowMiddle : Set.Icc (0 : ℚ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩
private def averaged : Formula Unit D := .avg .top (.neg .top)

-- Averaging is not disjunction or conjunction, even on Boolean operands.
example : (averaged.value word 0 : ℝ) = 1 / 2 := by
  change ((1 : ℝ) + (1 - 1)) / 2 = 1 / 2
  norm_num

-- The predicate uses every word, but not an arbitrary later position or a weak threshold.
example : averaged.ValidAbove belowMiddle := by
  intro π
  change ((1 / 4 : ℚ) : ℝ) < ((1 : ℝ) + (1 - 1)) / 2
  norm_num

example : ¬averaged.ValidAbove middle := by
  intro h
  have h' := h word
  change ((1 / 2 : ℚ) : ℝ) < ((1 : ℝ) + (1 - 1)) / 2 at h'
  norm_num at h'

-- A word with a false atom now refutes validity, even though the same atom is true
-- at the start of the one-step suffix. Quantification cannot be existential.
example : ¬(Formula.atom (D := D) ()).ValidAbove belowMiddle := by
  intro hv
  have hz := hv word
  have hfalse : (() : Unit) ∉ word 0 := by
    change ¬(0 = 1 ∧ () = ())
    simp
  change ((1 / 4 : ℚ) : ℝ) < ((if () ∈ word 0 then ⊤ else ⊥ : unitInterval) : ℝ) at hz
  rw [ite_eq_right hfalse] at hz
  norm_num at hz

example : (Formula.atom (D := D) ()).value (word.drop 1) 0 = ⊤ := by
  change (if () ∈ (word.drop 1) 0 then ⊤ else ⊥ : unitInterval) = ⊤
  exact ite_eq_left ⟨rfl, rfl⟩

example : ¬(Formula.next averaged).WithoutAverage := fun h => h

-- Averages in the right branch are forbidden, including below another constructor.
example : ¬(Formula.disj (.top : Formula Unit D) (.next averaged)).WithoutAverage :=
  fun h => h.2

example : ¬(Formula.until (.top : Formula Unit D) averaged).WithoutAverage := fun h => h.2

-- An immediate witness has an empty prefix, so a false left operand cannot block it.
example : witnessScore w (fun _ => 0) (fun _ => 1) 0 = half := by
  rw [witnessScore_zero]
  change half * 1 = half
  exact mul_one _

-- At delay one the prefix is weighted at delay zero, not at the witness delay.
example : witnessScore w (fun _ => 1) (fun _ => 1) 1 = half := by
  rw [witnessScore_one]
  change (1 : unitInterval) * 1 ⊓ (half * 1) = half
  rw [mul_one, mul_one]
  exact inf_eq_right.mpr half.property.2

-- A failed prefix at delay zero blocks every delayed witness. The right trace is
-- zero at the immediate witness, so the aggregate value is zero, not a later score.
example : untilScore (fun _ => 1) (fun _ => 0) (fun n => if n = 0 then 0 else 1) = 0 := by
  apply le_antisymm _ (show (⊥ : unitInterval) ≤ _ from bot_le)
  apply untilScore_le
  intro n
  cases n with
  | zero =>
    rw [witnessScore_zero]
    change (1 : unitInterval) * 0 ≤ 0
    rw [mul_zero]
  | succ n =>
    rw [witnessScore]
    refine (inf_le_right : _ ≤ _).trans ?_
    let j : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    refine (iInf_le (fun _ : Fin (n + 1) => (1 : unitInterval) * 0) j).trans ?_
    change (1 : unitInterval) * 0 ≤ 0
    rw [mul_zero]

private noncomputable def geometric : Discount where
  weight n := ⟨((1 : ℝ) / 2) ^ n,
    pow_nonneg (by norm_num) n, pow_le_one₀ (by norm_num) (by norm_num)⟩
  decreasing := by
    apply strictAnti_nat_of_succ_lt
    intro n
    change ((1 : ℝ) / 2) ^ (n + 1) < ((1 : ℝ) / 2) ^ n
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (by norm_num) _) (by norm_num)
  tendsto_zero := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private noncomputable def Dgeo : Set Discount := {geometric}
private noncomputable def delayed : Formula Unit Dgeo :=
  .discountUntil ⟨geometric, Set.mem_singleton _⟩ .top (.atom ())

-- At the unique witness one step ahead, a genuine geometric discount yields one half.
example : delayed.value word 0 = half := by
  let right (n : ℕ) : unitInterval := if n = 1 then ⊤ else ⊥
  have hv : delayed.value word 0 = untilScore geometric.weight (fun _ => ⊤) right := by
    classical
    simp only [delayed, Formula.value, Nat.zero_add]
    apply congrArg (untilScore geometric.weight (fun _ => ⊤))
    funext n
    have h : (() : Unit) ∈ word n ↔ n = 1 := by
      change (n = 1 ∧ () = ()) ↔ n = 1
      simp
    simp [right, h]
  rw [hv]
  have hw : witnessScore geometric.weight (fun _ => ⊤) right 1 = half := by
    rw [witnessScore_one]
    have h0 : geometric.weight 0 = (1 : unitInterval) := by
      apply Subtype.ext
      change ((1 : ℝ) / 2) ^ 0 = 1
      exact pow_zero _
    have h1 : geometric.weight 1 = half := by
      apply Subtype.ext
      change ((1 : ℝ) / 2) ^ 1 = (1 : ℝ) / 2
      exact pow_one _
    rw [h0, h1]
    change half * (1 : unitInterval) ⊓ ((1 : unitInterval) * 1) = half
    rw [mul_one, mul_one]
    exact inf_eq_left.mpr half.property.2
  refine le_antisymm (untilScore_le _ _ _ ?_) ?_
  · intro n
    by_cases hn : n = 1
    · subst n
      exact hw.le
    · simp only [witnessScore, right, ite_eq_right hn]
      have zeroBot : (⊥ : unitInterval) = 0 := rfl
      rw [zeroBot, mul_zero]
      exact inf_le_left.trans half.property.1
  · rw [← hw]
    exact witnessScore_le_untilScore _ _ _ _

-- Starting at the witness resets the delay to zero. Weighting by absolute position would
-- discount the only witness to one half instead of assigning the value one.
example : delayed.value word 1 = ⊤ := by
  apply le_antisymm le_top
  let left (j : ℕ) := (Formula.top : Formula Unit Dgeo).value word (1 + j)
  let right (j : ℕ) := (Formula.atom () : Formula Unit Dgeo).value word (1 + j)
  have h := witnessScore_le_untilScore geometric.weight left right 0
  rw [witnessScore_zero] at h
  have hz : geometric.weight 0 = 1 := Subtype.ext (pow_zero ((1 : ℝ) / 2))
  have hr : right 0 = ⊤ := by
    change (if () ∈ word 1 then ⊤ else ⊥ : unitInterval) = ⊤
    exact ite_eq_left ⟨rfl, rfl⟩
  rw [hz, hr, one_mul] at h
  simp only [delayed, Formula.value]
  exact h

-- Re-evaluating after the witness is not the same as returning its earlier value.
example : ((Formula.ofLTL (D := D) (.atom ())).value word 1 : ℝ) = 1 := by
  rw [Formula.value_ofLTL]
  have h : LTL.Word.SatisfiesAt (fun (s : Set Unit) a => a ∈ s) word 1 (.atom ()) := by
    change 1 = 1 ∧ () = ()
    exact ⟨rfl, rfl⟩
  change (truthValue _ : ℝ) = 1
  rw [truthValue_true h]
  rfl

-- The same imported translation lemma gives zero before the atom occurs.
example : (Formula.ofLTL (D := D) (.atom ())).value word 0 = ⊥ := by
  rw [Formula.value_ofLTL]
  apply truthValue_false
  change ¬ (0 = 1 ∧ () = ())
  exact fun h => Nat.zero_ne_one h.1

end Cslib.LTL.Discounted.Tests
