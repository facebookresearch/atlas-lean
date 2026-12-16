/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMissingWordStep

/-!
# Count distinct missing split words on TM2

Every continuing step consumes one framed word. The other list is preserved,
and the canonical count grows by exactly the last-occurrence contribution.
This is a polynomial count in the physical table sizes, not a loop over
numeric values in a payload.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Scan all words of the first list and accumulate those absent from the second.**

Source: derived here. -/
noncomputable def stackCountMissingWords (k : Fin 9 ↪ K) : Program K Unit :=
  iterate (stackMissingWordStep k)

/-- **The physical framing contains at least one bit per entry.**

Source: derived here. -/
theorem framed_word_count_le (words : List (List Bool)) :
    words.length ≤ (words.map delimit).flatten.length := by
  induction words with
  | nil => simp
  | cons w words ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
      length_delimit]
    omega

/-- **Actual run of the original one-sided distinct disagreement count.** The source list is
consumed, and the binary result is added to the existing count. The other word is preserved.

Source: derived here. -/
theorem stackCountMissingWords_run (k : Fin 9 ↪ K) (S : Store K) (words other : List (List Bool))
    (base L R : ℕ) (h0 : S (k 0) = (words.map delimit).flatten)
    (h1 : S (k 1) = (other.map delimit).flatten) (h2 : S (k 2) = encodeNat base)
    (he : ∀ i : Fin 9, 3 ≤ i.val → S (k i) = [])
    (hL0 : (S (k 0)).length ≤ L) (hL1 : (S (k 1)).length ≤ L)
    (hR : ∀ i ≤ base + words.length, (encodeNat i).length ≤ R) :
    Works (stackCountMissingWords k) ((words.length + 1) * missingWordStepCost L R) S
      (some ((), setTwo S (k 0) (k 2) [] (encodeNat (base + missingWords other words)))) := by
  let B := missingWordStepCost L R
  induction words generalizing S base with
  | nil =>
    have hEmpty : S (k 0) = [] := h0
    have heq : setTwo S (k 0) (k 2) [] (encodeNat base) = S := by
      unfold setTwo
      rw [← hEmpty, update_eq_self, ← h2, update_eq_self]
    have h := repeat_stop (stackMissingWordStep_nil k S hEmpty)
    have hTime : 2 ≤ B := by dsimp only [B, missingWordStepCost]; omega
    simpa only [stackCountMissingWords, missingWords, Nat.add_zero, List.length_nil, Nat.zero_add,
      Nat.one_mul, heq] using h.mono hTime
  | cons w words ih =>
    let tail := (words.map delimit).flatten
    let inc := if w ∈ words ∨ w ∈ other then 0 else 1
    let U := setTwo S (k 0) (k 2) tail (encodeNat (base + inc))
    have hb : (S (k 2)).length ≤ R := by
      rw [h2]
      exact hR _ (Nat.le_add_right _ _)
    have hStep : Works (stackMissingWordStep k) B S (some (true, U)) :=
      stackMissingWordStep_cons k S w words other base L R h0 h1 h2 he hL0 hL1 hb
    have hU {i : Fin 9} (h₀ : i ≠ 0) (h₂ : i ≠ 2) : U (k i) = S (k i) := by
      simp only [U, setTwo, update_of_ne (k.injective.ne h₀), update_of_ne (k.injective.ne h₂)]
    have hU0 : U (k 0) = tail := by
      have hh : k 0 ≠ k 2 := k.injective.ne (by decide)
      simp only [U, setTwo, update_self, update_of_ne hh]
    have hU2 : U (k 2) = encodeNat (base + inc) := update_self _ _ _
    have hU1 : U (k 1) = S (k 1) := hU (by decide) (by decide)
    have hUL0 : (U (k 0)).length ≤ L := by
      rw [hU0]
      rw [h0] at hL0
      change (delimit w ++ tail).length ≤ L at hL0
      rw [List.length_append] at hL0
      omega
    have hUE (i : Fin 9) (hi : 3 ≤ i.val) : U (k i) = [] := by
      have h0 : i ≠ 0 := by intro H; rw [H] at hi; omega
      have h2 : i ≠ 2 := by intro H; rw [H] at hi; omega
      exact (hU h0 h2).trans (he i hi)
    have hUR (i : ℕ) (hi : i ≤ base + inc + words.length) : (encodeNat i).length ≤ R := by
      apply hR
      have hc : inc ≤ 1 := by dsimp only [inc]; split <;> omega
      simp only [List.length_cons]
      omega
    have hRec := ih U (base + inc) hU0 (hU1.trans h1) hU2 hUE hUL0
      (by rwa [hU1]) hUR
    have hSum : base + inc + missingWords other words = base + missingWords other (w :: words) := by
      change base + inc + missingWords other words = base + (missingWords other words + inc)
      omega
    have hEnd (p : List Bool) : setTwo U (k 0) (k 2) [] p = setTwo S (k 0) (k 2) [] p := by
      funext j
      by_cases h₂ : j = k 2
      · subst j
        simp only [setTwo, update_self]
      by_cases h₀ : j = k 0
      · subst j
        simp only [setTwo, update_of_ne h₂, update_self]
      simp only [setTwo, U, update_of_ne h₂, update_of_ne h₀]
    rw [hSum, hEnd] at hRec
    have H := repeat_more hStep hRec
    change Works (iterate (stackMissingWordStep k)) (B + (words.length + 1) * B) S _ at H
    have hTime : B + (words.length + 1) * B = ((w :: words).length + 1) * B := by
      simp only [List.length_cons, Nat.add_mul (words.length + 1) 1 B, Nat.one_mul]
      omega
    simpa only [stackCountMissingWords, hTime] using H

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
