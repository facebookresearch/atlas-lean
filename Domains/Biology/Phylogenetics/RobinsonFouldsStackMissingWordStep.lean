/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsSideWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinarySucc
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFramedMember
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.GCongr

/-!
# Count a distinct side word at its last occurrence

Consume one framed side from the first list. Query its remaining suffix and
the other list without consuming either. Increment the canonical count
exactly when neither list contains that payload.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.BinarySucc
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The two membership queries share the needle and disposable copies and scratch.
def missingSuffixSlots : Fin 7 ↪ Fin 9 := ⟨![0, 4, 3, 5, 6, 7, 8], by decide⟩

def missingOtherSlots : Fin 7 ↪ Fin 9 := ⟨![1, 4, 3, 5, 6, 7, 8], by decide⟩

/-- **Consume one word and count it only if absent from the suffix and the other list.**

Source: derived here. -/
noncomputable def stackMissingWordStep (k : Fin 9 ↪ K) : Program K Bool :=
  bind (hasWord (k 0)) fun more =>
    if more then
      bind (splitFrame (k 0) (k 3) (k 4)) fun _ =>
        bind (framedMember (missingSuffixSlots.trans k)) fun later =>
          bind (framedMember (missingOtherSlots.trans k)) fun other =>
            bind (clear (k 3)) fun _ =>
              if later || other then pure true else bind (bump (k 2) (k 4)) fun _ => pure true
    else pure false

/-- **Uniform polynomial cost for a single missing-word row.** The two lists have bit length
at most `L` and the canonical accumulator has bit length at most `R`.

Source: derived here. -/
def missingWordStepCost (L R : ℕ) : ℕ :=
  2 * ((L + 1) * (5 * L + 8) + 3 * L + 4) + 2 * L + 2 * R + 7

/-- **The empty-input row terminates without changing the store.**

Source: derived here. -/
theorem stackMissingWordStep_nil (k : Fin 9 ↪ K) (S : Store K) (h : S (k 0) = []) :
    Works (stackMissingWordStep k) 2 S (some (false, S)) := by
  have hp : Works (hasWord (k 0)) 1 S (some (false, S)) := by
    simpa only [h, List.isEmpty_nil, Bool.not_true] using hasWord_run (k 0) S
  let cont (more : Bool) := if more then
    bind (splitFrame (k 0) (k 3) (k 4)) fun _ =>
      bind (framedMember (missingSuffixSlots.trans k)) fun later =>
        bind (framedMember (missingOtherSlots.trans k)) fun other =>
          bind (clear (k 3)) fun _ =>
            if later || other then pure true else bind (bump (k 2) (k 4)) fun _ => pure true
    else pure false
  exact bind_some (q := cont) hp (pure_run false S)

/-- **Actual bounded scan step with the exact last-occurrence increment.** All but the source
list and the canonical count stay unchanged, including the other list.

Source: derived here. -/
theorem stackMissingWordStep_cons (k : Fin 9 ↪ K) (S : Store K)
    (w : List Bool) (words other : List (List Bool)) (base L R : ℕ)
    (h0 : S (k 0) = delimit w ++ (words.map delimit).flatten)
    (h1 : S (k 1) = (other.map delimit).flatten) (h2 : S (k 2) = encodeNat base)
    (he : ∀ i : Fin 9, 3 ≤ i.val → S (k i) = [])
    (hL0 : (S (k 0)).length ≤ L) (hL1 : (S (k 1)).length ≤ L) (hR : (S (k 2)).length ≤ R) :
    Works (stackMissingWordStep k) (missingWordStepCost L R) S
      (some (true, setTwo S (k 0) (k 2) (words.map delimit).flatten
        (encodeNat (base + if w ∈ words ∨ w ∈ other then 0 else 1)))) := by
  let tail := (words.map delimit).flatten
  let T := setTwo S (k 0) (k 3) tail w
  let U := update S (k 0) tail
  let P := splitFrame (k 0) (k 3) (k 4)
  let Q := framedMember (missingSuffixSlots.trans k)
  let A := framedMember (missingOtherSlots.trans k)
  let B := (L + 1) * (5 * L + 8) + 3 * L + 4
  have hFit : tail.length ≤ L ∧ w.length ≤ L := by
    rw [h0, List.length_append, length_delimit] at hL0
    exact ⟨by dsimp [tail]; omega, by omega⟩
  have hPeek : Works (hasWord (k 0)) 1 S (some (true, S)) := by
    have hp := hasWord_run (k 0) S
    have hn : S (k 0) ≠ [] := by rw [h0]; cases w <;> simp [delimit]
    cases h : S (k 0) with
    | nil => exact (hn h).elim
    | cons a as => simpa only [h, List.isEmpty_cons, Bool.not_false] using hp
  have hp := splitFrame_run (k 0) (k 3) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) S (he 4 (by decide))
  rw [show undelimit (S (k 0)) = some (w, tail) by rw [h0, undelimit_delimit]] at hp
  have hP : Works P (L + 2) S (some ((), T)) := by
    have hh : Works P ((S (k 0)).length + 2) S (some ((), T)) := by
      simpa only [Option.map_some, he 3 (by decide), List.append_nil] using hp
    exact hh.mono (Nat.add_le_add_right hL0 2)
  have hT0 : T (k 0) = tail := by
    have hh : k 0 ≠ k 3 := k.injective.ne (by decide)
    simp only [T, setTwo, update_of_ne hh, update_self]
  have hT3 : T (k 3) = w := update_self _ _ _
  have hT {i : Fin 9} (h₀ : i ≠ 0) (h₃ : i ≠ 3) : T (k i) = S (k i) := by
    simp only [T, setTwo, update_of_ne (k.injective.ne h₀), update_of_ne (k.injective.ne h₃)]
  have hTmp (i : Fin 9) (hi : 4 ≤ i.val) (h₀ : i ≠ 0) (h₃ : i ≠ 3) : T (k i) = [] :=
    (hT h₀ h₃).trans (he i (Nat.le_trans (by decide) hi))
  have hq := framedMember_run (missingSuffixSlots.trans k) T words hT0
    (hTmp 4 (by decide) (by decide) (by decide)) (hTmp 5 (by decide) (by decide) (by decide))
    (hTmp 6 (by decide) (by decide) (by decide)) (hTmp 7 (by decide) (by decide) (by decide))
    (hTmp 8 (by decide) (by decide) (by decide))
  change Works Q (((T (k 0)).length + 1) * (2 * (T (k 0)).length + 3 * (T (k 3)).length + 8) +
    3 * (T (k 0)).length + 4) T (some (decide (T (k 3) ∈ words), T)) at hq
  rw [hT0, hT3] at hq
  have hMemBudget (Len : ℕ) (hlen : Len ≤ L) :
      (Len + 1) * (2 * Len + 3 * w.length + 8) + 3 * Len + 4 ≤ B := by
    have hw := hFit.2
    have hm := Nat.mul_le_mul (Nat.add_le_add_right hlen 1)
      (show 2 * Len + 3 * w.length + 8 ≤ 5 * L + 8 by omega)
    dsimp only [B]
    omega
  have hQ : Works Q B T (some (decide (w ∈ words), T)) := hq.mono (hMemBudget _ hFit.1)
  have hT1 : T (k 1) = S (k 1) := hT (by decide) (by decide)
  have ha := framedMember_run (missingOtherSlots.trans k) T other (hT1.trans h1)
    (hTmp 4 (by decide) (by decide) (by decide)) (hTmp 5 (by decide) (by decide) (by decide))
    (hTmp 6 (by decide) (by decide) (by decide)) (hTmp 7 (by decide) (by decide) (by decide))
    (hTmp 8 (by decide) (by decide) (by decide))
  change Works A (((T (k 1)).length + 1) * (2 * (T (k 1)).length + 3 * (T (k 3)).length + 8) +
    3 * (T (k 1)).length + 4) T (some (decide (T (k 3) ∈ other), T)) at ha
  rw [hT1, hT3] at ha
  have hA : Works A B T (some (decide (w ∈ other), T)) := ha.mono (hMemBudget _ hL1)
  have hClean : update T (k 3) [] = U := by
    unfold T setTwo U
    rw [update_idem]
    have h : update S (k 0) tail (k 3) = [] :=
      (update_of_ne (k.injective.ne (by decide : (3 : Fin 9) ≠ 0)) _ _).trans (he 3 (by decide))
    rw [← h, update_eq_self]
  have hClear := clear_run (k 3) T
  rw [hT3, hClean] at hClear
  have hClear' : Works (clear (k 3)) (L + 1) T (some ((), U)) :=
    hClear.mono (Nat.add_le_add_right hFit.2 1)
  let post (later other : Bool) : Program K Bool :=
    if later || other then pure true else bind (bump (k 2) (k 4)) fun _ => pure true
  let clean (later other : Bool) := bind (clear (k 3)) fun _ => post later other
  let queryOther (later : Bool) := bind A (clean later)
  let queryMore (_ : Unit) := bind Q queryOther
  let first (more : Bool) := if more then bind P queryMore else pure false
  let l := decide (w ∈ words)
  let o := decide (w ∈ other)
  have hLogic : (l || o) = decide (w ∈ words ∨ w ∈ other) := by
    apply Bool.eq_iff_iff.mpr
    simp only [l, o, Bool.or_eq_true, decide_eq_true_eq]
  have hU2 : U (k 2) = S (k 2) := update_of_ne (k.injective.ne (by decide : (2 : Fin 9) ≠ 0)) _ _
  have hPost : Works (post l o) (2 * R + 3) U
      (some (true, setTwo S (k 0) (k 2) tail
        (encodeNat (base + if w ∈ words ∨ w ∈ other then 0 else 1)))) := by
    by_cases h : w ∈ words ∨ w ∈ other
    · have hStore : setTwo S (k 0) (k 2) tail (encodeNat base) = U := by
        unfold setTwo
        rw [← h2, ← hU2]
        exact update_eq_self _ _
      have hp := (pure_run true U).mono (show 1 ≤ 2 * R + 3 by omega)
      simpa only [post, hLogic, decide_eq_true h, ite_true, ite_eq_left h, Nat.add_zero, hStore]
        using hp
    · have hU4 : U (k 4) = [] :=
        (update_of_ne (k.injective.ne (by decide : (4 : Fin 9) ≠ 0)) _ _).trans (he 4 (by decide))
      have hb := bump_run (k 2) (k 4) (k.injective.ne (by decide)) U hU4
      rw [hU2, h2, BinarySucc.incBits_encodeNat] at hb
      have hBump : Works (bump (k 2) (k 4)) (2 * R + 2) U
          (some ((), setTwo S (k 0) (k 2) tail (encodeNat (base + 1)))) := by
        have hSize : (encodeNat base).length ≤ R := by rwa [← h2]
        exact hb.mono (by omega)
      have hp := bind_some (q := fun _ : Unit => pure true) hBump (pure_run true _)
      simpa only [post, hLogic, decide_eq_false h, Bool.false_eq_true, ite_false, ite_eq_right h]
        using hp
  have h := bind_some (q := first) hPeek (bind_some (q := queryMore) hP
    (bind_some (q := queryOther) hQ (bind_some (q := clean l) hA
      (bind_some (q := fun _ : Unit => post l o) hClear' hPost))))
  have hTime : 1 + (L + 2 + (B + (B + (L + 1 + (2 * R + 3))))) ≤ missingWordStepCost L R := by
    dsimp only [missingWordStepCost, B]
    omega
  exact h.mono hTime

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
