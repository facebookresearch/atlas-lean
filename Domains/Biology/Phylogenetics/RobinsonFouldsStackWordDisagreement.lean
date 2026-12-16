/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMissingWords
public import Mathlib.Data.Fin.VecNotation

/-!
# Compute both directions of split-word disagreement on TM2

Run the last-occurrence scan on a copy of each list, with the other original
list as its comparison table. The second scan adds to the first count.
The original lists and all scratch are preserved in the result.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Both directions consume a copy on 3 and accumulate into 2.
def missingLeftSlots : Fin 9 ↪ Fin 10 := ⟨![3, 1, 2, 4, 5, 6, 7, 8, 9], by decide⟩

def missingRightSlots : Fin 9 ↪ Fin 10 := ⟨![3, 0, 2, 4, 5, 6, 7, 8, 9], by decide⟩

/-- **Count exact disagreement in both directions between two framed word lists.**

Source: derived here. -/
noncomputable def stackWordDisagreement (k : Fin 10 ↪ K) : Program K Unit :=
  bind (copy (k 0) (k 3) (k 5)) fun _ =>
    bind (stackCountMissingWords (missingLeftSlots.trans k)) fun _ =>
      bind (copy (k 1) (k 3) (k 5)) fun _ =>
        stackCountMissingWords (missingRightSlots.trans k)

/-- **A polynomial bound on the complete disagreement count.**

Source: derived here. -/
def wordDisagreementCost (B : ℕ) : ℕ :=
  let perSide := (B + 1) * missingWordStepCost B (2 * B)
  (2 * B + 2) + (perSide + ((2 * B + 2) + perSide))

/-- **Each scanned word can contribute at most one to a missing-word count.**

Source: derived here. -/
theorem missingWords_le_length (left right : List (List Bool)) :
    missingWords right left ≤ left.length := by
  induction left with
  | nil => rfl
  | cons w words ih =>
    simp only [missingWords, List.length_cons]
    split <;> omega

/-- **Actual bounded two-sided count with exact multiplicities collapsed.** A side word
contributes at most once, regardless of repeats in either list.

Source: derived here. -/
theorem stackWordDisagreement_run (k : Fin 10 ↪ K) (S : Store K) (left right : List (List Bool))
    (B : ℕ) (h0 : S (k 0) = (left.map delimit).flatten)
    (h1 : S (k 1) = (right.map delimit).flatten) (he : ∀ i : Fin 10, 2 ≤ i.val → S (k i) = [])
    (hB0 : (S (k 0)).length ≤ B) (hB1 : (S (k 1)).length ≤ B) :
    Works (stackWordDisagreement k) (wordDisagreementCost B) S
      (some ((), update S (k 2)
        (encodeNat (missingWords right left + missingWords left right)))) := by
  let A := update S (k 3) (S (k 0))
  let m := missingWords right left
  let T := update S (k 2) (encodeNat m)
  let U := update T (k 3) (S (k 1))
  let P := copy (k 0) (k 3) (k 5)
  let Q := stackCountMissingWords (missingLeftSlots.trans k)
  let R := copy (k 1) (k 3) (k 5)
  let V := stackCountMissingWords (missingRightSlots.trans k)
  let C := (B + 1) * missingWordStepCost B (2 * B)
  have hLenL : left.length ≤ B := by
    have h := framed_word_count_le left
    rw [← h0] at h
    exact h.trans hB0
  have hLenR : right.length ≤ B := by
    have h := framed_word_count_le right
    rw [← h1] at h
    exact h.trans hB1
  have hBin (i : ℕ) (hi : i ≤ 2 * B) : (encodeNat i).length ≤ 2 * B := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    exact hi.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have hA {i : Fin 10} (hi : i ≠ 3) : A (k i) = S (k i) := update_of_ne (k.injective.ne hi) _ _
  have hA3 : A (k 3) = S (k 0) := update_self _ _ _
  have hA1 : A (k 1) = S (k 1) := hA (by decide)
  have hp : Works P (2 * B + 2) S (some ((), A)) := by
    have h := copy_run (k 0) (k 3) (k 5) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S (he 5 (by decide))
    have H : Works P (2 * (S (k 0)).length + 2) S (some ((), A)) := by
      simpa only [he 3 (by decide), List.append_nil] using h
    exact H.mono (by omega)
  have hLs : ∀ i : Fin 9, 3 ≤ i.val → 2 ≤ (missingLeftSlots i).val ∧
      missingLeftSlots i ≠ 3 := by decide
  have hq := stackCountMissingWords_run (missingLeftSlots.trans k) A left right 0 B (2 * B)
    (hA3.trans h0) (hA1.trans h1) ((hA (by decide)).trans (he 2 (by decide)))
    (fun i hi => (hA (hLs i hi).2).trans (he _ (hLs i hi).1))
    ((congrArg List.length hA3).trans_le hB0) ((congrArg List.length hA1).trans_le hB1)
    (fun i hi => hBin i (by omega))
  have hBack : setTwo A (k 3) (k 2) [] (encodeNat (0 + m)) = T := by
    have hReset : update A (k 3) [] = S := by
      unfold A
      rw [update_idem, ← he 3 (by decide), update_eq_self]
    unfold T setTwo
    rw [hReset, Nat.zero_add]
  change Works Q ((left.length + 1) * missingWordStepCost B (2 * B)) A
    (some ((), setTwo A (k 3) (k 2) [] (encodeNat (0 + m)))) at hq
  rw [hBack] at hq
  have hQ : Works Q C A (some ((), T)) :=
    hq.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hLenL 1))
  have hT {i : Fin 10} (hi : i ≠ 2) : T (k i) = S (k i) := update_of_ne (k.injective.ne hi) _ _
  have hT1 : T (k 1) = S (k 1) := hT (by decide)
  have hT3 : T (k 3) = [] := (hT (by decide)).trans (he 3 (by decide))
  have hr : Works R (2 * B + 2) T (some ((), U)) := by
    have h := copy_run (k 1) (k 3) (k 5) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) T
      ((hT (by decide)).trans (he 5 (by decide)))
    have H : Works R (2 * (S (k 1)).length + 2) T (some ((), U)) := by
      simpa only [hT1, hT3, List.append_nil] using h
    exact H.mono (by omega)
  have hU {j : Fin 10} (hi : j ≠ 3) : U (k j) = T (k j) := update_of_ne (k.injective.ne hi) _ _
  have hU3 : U (k 3) = S (k 1) := update_self _ _ _
  have hU0 : U (k 0) = S (k 0) := (hU (by decide)).trans (hT (by decide))
  have hU2 : U (k 2) = encodeNat m := (hU (by decide)).trans (update_self _ _ _)
  have hRs : ∀ i : Fin 9, 3 ≤ i.val → 2 ≤ (missingRightSlots i).val ∧
      missingRightSlots i ≠ 3 ∧ missingRightSlots i ≠ 2 := by decide
  have hm : m ≤ B := (missingWords_le_length left right).trans hLenL
  have hv := stackCountMissingWords_run (missingRightSlots.trans k) U right left m B (2 * B)
    (hU3.trans h1) (hU0.trans h0) hU2
    (fun i hi => (hU (hRs i hi).2.1).trans
      ((hT (hRs i hi).2.2).trans (he _ (hRs i hi).1)))
    ((congrArg List.length hU3).trans_le hB1) ((congrArg List.length hU0).trans_le hB0)
    (fun i hi => hBin i (by omega))
  have hEnd (w : List Bool) : setTwo U (k 3) (k 2) [] w = update S (k 2) w := by
    have hReset : update U (k 3) [] = T := by
      unfold U
      rw [update_idem, ← hT3, update_eq_self]
    unfold setTwo
    rw [hReset]
    unfold T
    rw [update_idem]
  change Works V ((right.length + 1) * missingWordStepCost B (2 * B)) U
    (some ((), setTwo U (k 3) (k 2) [] (encodeNat (m + missingWords left right)))) at hv
  rw [hEnd] at hv
  have hV : Works V C U
      (some ((), update S (k 2) (encodeNat (m + missingWords left right)))) :=
    hv.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hLenR 1))
  exact bind_some (q := fun _ : Unit => bind Q fun _ => bind R fun _ => V) hp
    (bind_some (q := fun _ : Unit => bind R fun _ => V) hQ
      (bind_some (q := fun _ : Unit => V) hr hV))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
