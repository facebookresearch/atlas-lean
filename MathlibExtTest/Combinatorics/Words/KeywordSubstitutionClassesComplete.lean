/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.KeywordSubstitutionClassesComplete

/-!
# Tests for keyword substitution classes and `m`-step Fibonacci partial sums
-/

namespace MetaMathlibExt.Test

/-- Positive check for `keywordEquiv_append_iff`: equivalence is preserved by right and left
concatenation. -/
example {m n n' : ℕ} (a : Fin (m + 1) → Bool) (u v : Fin n → Bool) (w : Fin n' → Bool) :
    (KeywordEquiv a u v ↔ KeywordEquiv a (Fin.append u w) (Fin.append v w)) ∧
      (KeywordEquiv a u v ↔ KeywordEquiv a (Fin.append w u) (Fin.append w v)) :=
  keywordEquiv_append_iff a u v w

/-- Positive check for `even_count_min_of_keywordActsCompletely`. -/
example {m n : ℕ} (a : Fin (m + 1) → Bool) (i : ℕ) (hi : i < n) (l : List ℕ)
    (hl : ∀ j ∈ l, i < j)
    (hcomm : (fun u : Fin n → Bool => keywordSimpleMap a i (keywordListApply a l u)) ≠
      fun u => keywordListApply a l (keywordSimpleMap a i u))
    (hacts : ∃ x : Fin n → Bool, KeywordActsCompletely a (i :: (l ++ [i])) x) :
    ∀ j ∈ l, (∀ j' ∈ l, j ≤ j') → Even (l.count j) :=
  even_count_min_of_keywordActsCompletely a i hi l hl hcomm hacts

/-- Positive check for `card_quot_keywordEquiv_eq_sum_mStepFibonacci`: for `m = 1`
(keyword of length `2`), the `1`-step Fibonacci numbers are identically `1`, so there are
`n + 1` equivalence classes on length-`n` binary words. -/
example (n : ℕ) (hn : 1 ≤ n) (a : Fin 2 → Bool) :
    Nat.card (Quot (KeywordEquiv (n := n) a)) = n + 1 := by
  have h := card_quot_keywordEquiv_eq_sum_mStepFibonacci 1 n le_rfl hn (fun _ => 1) rfl
    (fun k hk1 hk2 => by omega) (fun k _ => by simp) a
  simpa using h

/-- Positive check for `card_singleton_classes_eq_iff`: a keyword and its negation have the same
number of singleton classes at every length. -/
example {m : ℕ} (a : Fin (m + 1) → Bool) :
    ∀ n : ℕ, Nat.card {u : Fin n → Bool // ∀ v, KeywordEquiv a u v → v = u} =
      Nat.card {u : Fin n → Bool // ∀ v, KeywordEquiv (fun t => !a t) u v → v = u} := by
  refine (card_singleton_classes_eq_iff a (fun t => !a t)).mpr fun i _ _ => ?_
  have hmap : List.ofFn (fun t => !a t) = (List.ofFn a).map not := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, ← List.map_take, ← List.map_drop, List.map_map]
  have hcomp : not ∘ not = id := by funext x; cases x <;> rfl
  rw [hcomp, List.map_id]
  have hnot_inj : Function.Injective not := fun x y h => by revert h; cases x <;> cases y <;> decide
  have hinj : Function.Injective (List.map not) := List.map_injective_iff.mpr hnot_inj
  constructor
  · rintro (h | h)
    · left; rw [h]
    · right; rw [h, List.map_map, hcomp, List.map_id]
  · rintro (h | h)
    · left; exact hinj h
    · right
      have h' : List.map not (List.take i (List.ofFn a)) =
          List.map not (List.map not (List.drop (m + 1 - i) (List.ofFn a))) := by
        simpa only [List.map_map, hcomp, List.map_id] using h
      exact hinj h'

/-- Negative boundary check: keywords `000` and `001` have different overlap sets (`i = 2` holds
for `000` and fails for `001`), so they do not have the same number of singleton classes at all
lengths. -/
example :
    let a : Fin 3 → Bool := fun _ => false
    let b : Fin 3 → Bool := fun t => t.val == 2
    ¬ (∀ n : ℕ,
      Nat.card {u : Fin n → Bool // ∀ v, KeywordEquiv a u v → v = u} =
      Nat.card {u : Fin n → Bool // ∀ v, KeywordEquiv b u v → v = u}) := by
  intro a b h
  have h2 := (card_singleton_classes_eq_iff a b).mp h 2 (by omega) (by omega)
  have hl : (List.ofFn a).take 2 = (List.ofFn a).drop 1 := by decide
  have hr : ¬ ((List.ofFn b).take 2 = (List.ofFn b).drop 1 ∨
      (List.ofFn b).take 2 = ((List.ofFn b).drop 1).map not) := by decide
  exact hr (h2.mp (Or.inl hl))

end MetaMathlibExt.Test
