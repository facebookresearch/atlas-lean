/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.ProperClauseSatisfiabilityProbability

/-!
# Tests for the support-then-signs law of a random proper-clause formula

On ordered pairs of proper `2`-clauses on `3` variables, the constantly-true event has
counting probability one and the constantly-false event counting probability zero; the
support-then-signs law turns these into the corresponding signed-support sums. On a single
proper `2`-clause on `3` variables, the event fixing the clause support to the first two
variables has counting probability one third, with its signed-support sum.

## Main results

* `CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability.prob_eq_one_of_forall`:
  an everywhere-true event has counting probability one.
* `CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability.prob_eq_zero_of_forall_not`:
  a nowhere-true event has counting probability zero.
* `CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability.supportSign_sum_true`:
  the signed-support sum for the true event is one.
* `CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability.supportSign_sum_false`:
  the signed-support sum for the false event is zero.
* `CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability.supportSign_sum_support`:
  the signed-support sum for the support-fixing event is one third.
* `CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability.prob_support_eq_one_third`:
  the support-fixing event on single clauses has counting probability one third.
-/

namespace CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability

open scoped BigOperators
open Cslib.Combinatorics.RandomKSat
open MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted

open scoped Classical in
/-- On ordered pairs of proper `2`-clauses on `3` variables, an event true of every formula
has counting probability one. -/
theorem prob_eq_one_of_forall (event : Formula 3 2 2 → Prop) (hall : ∀ F, event F) :
    formulaProbability 3 2 2 event = 1 := by
  have hpos : 0 < Fintype.card (Formula 3 2 2) :=
    Fintype.card_pos_iff.mpr
      ⟨fun _ => ⟨fun i => if i.val < 2 then some true else none, by decide⟩⟩
  have hne : ((Fintype.card (Formula 3 2 2) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  have hcongr : Fintype.card { F : Formula 3 2 2 // event F }
      = Fintype.card (Formula 3 2 2) := by
    refine Fintype.card_congr
      ⟨Subtype.val, fun F => ⟨F, hall F⟩, fun _ => rfl, fun _ => rfl⟩
  unfold formulaProbability
  rw [hcongr]
  exact div_self hne

open scoped Classical in
/-- On ordered pairs of proper `2`-clauses on `3` variables, an event true of no formula has
counting probability zero. -/
theorem prob_eq_zero_of_forall_not (event : Formula 3 2 2 → Prop)
    (hall : ∀ F, ¬ event F) : formulaProbability 3 2 2 event = 0 := by
  have hempty : Fintype.card { F : Formula 3 2 2 // event F } = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun F => hall F.val F.property⟩
  unfold formulaProbability
  rw [hempty]
  simp

/-- The signed-support sum for the constantly-true event on `2`-clause pairs on `3` variables
is one: every summand counts. -/
theorem supportSign_sum_true :
    (∑ G : Fin 2 → (Σ s : { s : Finset (Fin 3) // s.card = 2 }, ↥s.val → Bool),
      ∏ j : Fin 2, ((1 / ((3 : ℕ).choose 2 : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ))) = 1 := by
  have h := formulaProbability_eq_support_sign_product 3 2 2 (by decide) (fun _ => True)
  rw [prob_eq_one_of_forall _ (fun _ => trivial)] at h
  simpa only [ite_true] using h.symm

/-- The signed-support sum for the constantly-false event on `2`-clause pairs on `3` variables
is zero: no summand counts. -/
theorem supportSign_sum_false :
    (∑ G : Fin 2 → (Σ s : { s : Finset (Fin 3) // s.card = 2 }, ↥s.val → Bool),
      if (fun _ => False) (fun j => (clauseEquiv 3 2).symm (G j)) then
        ∏ j : Fin 2, ((1 / ((3 : ℕ).choose 2 : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ))
      else 0) = 0 := by
  have h := formulaProbability_eq_support_sign_product 3 2 2 (by decide) (fun _ => False)
  rw [prob_eq_zero_of_forall_not _ (fun _ => not_false)] at h
  simpa only [ite_false] using h.symm

/-- The signed-support sum for the support-fixing event on single `2`-clauses on `3` variables
is one third: the four signed supports avoiding the third variable each contribute one
twelfth. -/
theorem supportSign_sum_support :
    (∑ G : Fin 1 → (Σ s : { s : Finset (Fin 3) // s.card = 2 }, ↥s.val → Bool),
      if (fun F : Formula 3 2 1 => (F 0).val 2 = none)
          (fun j => (clauseEquiv 3 2).symm (G j)) then
        ∏ j : Fin 1, ((1 / ((3 : ℕ).choose 2 : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ))
      else 0) = 1 / 3 := by
  have hw : ∀ G : Fin 1 → (Σ s : { s : Finset (Fin 3) // s.card = 2 }, ↥s.val → Bool),
      (∏ j : Fin 1, ((1 / ((3 : ℕ).choose 2 : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ)))
        = 1 / 12 := by
    intro G
    rw [Fintype.prod_unique]
    have hdef : (default : Fin 1) = 0 := Subsingleton.elim _ _
    rw [hdef, Finset.prod_const, Finset.card_univ, Fintype.card_coe, (G 0).1.2]
    have h32 : (3 : ℕ).choose 2 = 3 := by decide
    rw [h32]
    norm_num
  have hif : ∀ G : Fin 1 → (Σ s : { s : Finset (Fin 3) // s.card = 2 }, ↥s.val → Bool),
      (if (fun F : Formula 3 2 1 => (F 0).val 2 = none)
          (fun j => (clauseEquiv 3 2).symm (G j)) then
        ∏ j : Fin 1, ((1 / ((3 : ℕ).choose 2 : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ))
      else 0)
      = (if (fun F : Formula 3 2 1 => (F 0).val 2 = none)
          (fun j => (clauseEquiv 3 2).symm (G j)) then (1 / 12 : ℝ) else 0) := by
    intro G
    rw [hw G]
  have hcount : (Finset.univ.filter
      (fun G : Fin 1 → (Σ s : { s : Finset (Fin 3) // s.card = 2 }, ↥s.val → Bool) =>
        (fun F : Formula 3 2 1 => (F 0).val 2 = none)
          (fun j => (clauseEquiv 3 2).symm (G j)))).card = 4 := by
    decide
  rw [Finset.sum_congr rfl (fun G _ => hif G), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, hcount]
  norm_num

/-- On single proper `2`-clauses on `3` variables, the event fixing the clause support to the
first two variables has counting probability one third, by the support-then-signs law. -/
theorem prob_support_eq_one_third :
    formulaProbability 3 2 1 (fun F : Formula 3 2 1 => (F 0).val 2 = none) = 1 / 3 := by
  have h := formulaProbability_eq_support_sign_product 3 2 1 (by decide)
    (fun F : Formula 3 2 1 => (F 0).val 2 = none)
  rw [← supportSign_sum_support, h]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  dsimp only []
  by_cases hc : (fun F : Formula 3 2 1 => (F 0).val 2 = none)
    (fun j => (clauseEquiv 3 2).symm (G j))
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

end CSLibExtTest.Combinatorics.ProperClauseSatisfiabilityProbability
