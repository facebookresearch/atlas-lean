/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeftProjectedBit
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeafRowIndex
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackIndexedUnaryCopy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackSameIndexedLabel
import Mathlib.Tactic.GCongr

/-!
# Query the original right-tree mask at a matched target vertex

Take the target from the original source row, using its raw framing and
numeric decoder. Convert just that bounded target to a physical index,
query the right mask, and clear the two temporary target words.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Read the raw row indexed by the source vertex and write the canonical target into 11.
def mappedMaskRowSlots : Fin 10 ↪ Fin 20 :=
  ⟨![3, 2, 13, 14, 15, 16, 4, 17, 18, 11], by decide⟩

-- Convert the checked canonical target into physical index 12.
def mappedMaskIndexSlots : Fin 7 ↪ Fin 20 := ⟨![11, 12, 5, 13, 14, 15, 16], by decide⟩

-- Preserve the right graph mask inputs; only the private target fields will be cleared.
def mappedMaskReadSlots : Fin 13 ↪ Fin 20 :=
  ⟨![6, 7, 12, 5, 8, 13, 14, 15, 9, 16, 17, 18, 19], by decide⟩

/-- **Read the original mask at a source row's matched target.** The caller supplies an
existing row with a valid target; success restores the entire store.

Source: derived here. -/
noncomputable def stackMappedMaskBit (k : Fin 20 ↪ K) : Program K Bool :=
  bind (stackLeafRowIndex (mappedMaskRowSlots.trans k)) fun _ =>
    bind (indexedUnaryCopy (mappedMaskIndexSlots.trans k)) fun _ =>
      bind (stackMaskAt (mappedMaskReadSlots.trans k)) fun bit =>
        bind (clear (k 11)) fun _ => bind (clear (k 12)) fun _ => pure bit

/-- **The uniform polynomial cost of a matched-target mask query.** The bound applies to the
physical indices and the raw table lengths, not the numeric values of arbitrary label words.

Source: derived here. -/
def mappedMaskBitCost (B : ℕ) : ℕ :=
  (indexedLabelReadCost B B + (7 * B + 5 * B + 16)) +
    (((B + 1) * (3 * B + 2 * B + 8) + 3 * B + B + 4) +
      (maskAtCost B B + (B + 1 + (B + 1 + 1))))

/-- **Actual polynomial run at the exact validated row target.** The resulting bit is the
original `audMask` bit and not a relabeled or rounded value.

Source: derived here. -/
theorem stackMappedMaskBit_run (k : Fin 20 ↪ K) (S : Store K) {n : ℕ} (u v w : Fin n)
    (rows : List ℕ) (i : ℕ) (raw : List Bool) (masks : List ℕ) (B : ℕ)
    (hr : bitDecode (α := List ℕ) raw = some masks)
    (h2 : (S (k 2)).length = i) (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows)
    (hRow : rows[i]? = some w.val) (h4 : S (k 4) = encodeNat n) (h5 : (S (k 5)).length = n)
    (h6 : (S (k 6)).length = u.val) (h7 : (S (k 7)).length = v.val)
    (h8 : (S (k 8)).length = n * n) (h9 : S (k 9) = raw ++ List.replicate (n * n * n) false)
    (he : ∀ j : Fin 20, 11 ≤ j.val → S (k j) = [])
    (hb : ∀ j : Fin 20, j ≠ 10 → (S (k j)).length ≤ B) :
    Works (stackMappedMaskBit k) (mappedMaskBitCost B) S
      (some (audMask masks (u, v) w, S)) := by
  let ka := mappedMaskRowSlots.trans k
  let kb := mappedMaskIndexSlots.trans k
  let kc := mappedMaskReadSlots.trans k
  let P := stackLeafRowIndex ka
  let Q := indexedUnaryCopy kb
  let M := stackMaskAt kc
  let aCost := indexedLabelReadCost B B + (7 * B + 5 * B + 16)
  let bCost := (B + 1) * (3 * B + 2 * B + 8) + 3 * B + B + 4
  let T := update S (k 11) (encodeNat w.val)
  let U := update T (k 12) (List.replicate w.val true)
  let V := update U (k 11) []
  have hIB : i ≤ B := by rw [← h2]; exact hb 2 (by decide)
  have hNB : n ≤ B := by rw [← h5]; exact hb 5 (by decide)
  have hWB : w.val ≤ B := w.isLt.le.trans hNB
  have hEncode : (encodeNat w.val).length ≤ B := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    exact hWB.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have ha : ∀ j : Fin 10, 2 ≤ j.val → j ≠ 6 → 11 ≤ (mappedMaskRowSlots j).val := by decide
  have hp := stackLeafRowIndex_run ka S rows i w.val n h3 h2 hRow h4
    (fun j hj hn => he _ (ha j hj hn))
  rw [ite_eq_left w.isLt] at hp
  have hP : Works P aCost S (some ((), T)) := by
    apply hp.mono
    have h3b := hb 3 (by decide)
    have h4b := hb 4 (by decide)
    change indexedLabelReadCost (S (k 3)).length i +
      (7 * (S (k 3)).length + 5 * (S (k 4)).length + 16) ≤ aCost
    dsimp only [aCost, indexedLabelReadCost]
    gcongr
  have hT {j : Fin 20} (hj : j ≠ 11) : T (k j) = S (k j) := update_of_ne (k.injective.ne hj) _ _
  have hU {j : Fin 20} (h₁ : j ≠ 11) (h₂ : j ≠ 12) : U (k j) = S (k j) :=
    (update_of_ne (k.injective.ne h₂) _ _).trans (hT h₁)
  have hT11 : T (k 11) = encodeNat w.val := update_self _ _ _
  have hT5 : T (k 5) = S (k 5) := hT (by decide)
  have hT12 : T (k 12) = [] := (hT (by decide)).trans (he 12 (by decide))
  have hTEmpty (j : Fin 20) (hj : 11 ≤ j.val) (hn : j ≠ 11) : T (k j) = [] :=
    (hT hn).trans (he j hj)
  have hq := indexedUnaryCopy_run kb T w.val hT11
    (hTEmpty 13 (by decide) (by decide)) (hTEmpty 14 (by decide) (by decide))
    (hTEmpty 15 (by decide) (by decide)) (hTEmpty 16 (by decide) (by decide))
  change Works Q (((T (k 5)).length + 1) * (3 * (T (k 11)).length + 2 * (T (k 5)).length + 8) +
    3 * (T (k 5)).length + (T (k 11)).length + 4) T
    (if w.val ≤ (T (k 5)).length then
      some ((), update T (k 12) (List.replicate w.val true ++ T (k 12))) else none) at hq
  rw [hT5, h5, hT11, ite_eq_left w.isLt.le, hT12, List.append_nil] at hq
  have hQ : Works Q bCost T (some ((), U)) := by
    apply hq.mono
    dsimp only [bCost]
    gcongr
  have hc : ∀ j : Fin 13, 5 ≤ j.val → j ≠ 8 → 11 ≤ (mappedMaskReadSlots j).val ∧
      mappedMaskReadSlots j ≠ 11 ∧ mappedMaskReadSlots j ≠ 12 := by decide
  have hU12 : U (k 12) = List.replicate w.val true := update_self _ _ _
  have hLen12 : (U (k 12)).length = w.val := by rw [hU12, List.length_replicate]
  have hLen {j : Fin 20} (h₁ : j ≠ 11) (h₂ : j ≠ 12) :
      (U (k j)).length = (S (k j)).length := congrArg List.length (hU h₁ h₂)
  have hM := stackMaskAt_run kc U u v w raw masks hr
    ((hLen (by decide) (by decide)).trans h6) ((hLen (by decide) (by decide)).trans h7)
    hLen12 ((hLen (by decide) (by decide)).trans h5) ((hLen (by decide) (by decide)).trans h8)
    ((hU (by decide) (by decide)).trans h9)
    (fun j hj hn => (hU (hc j hj hn).2.1 (hc j hj hn).2.2).trans (he _ (hc j hj hn).1))
  let bit := audMask masks (u, v) w
  have hM' : Works M (maskAtCost B B) U (some (bit, U)) := by
    apply hM.mono
    change maskAtCost n (U (k 9)).length ≤ maskAtCost B B
    rw [hLen (j := 9) (by decide) (by decide)]
    have h9b := hb 9 (by decide)
    dsimp only [maskAtCost]
    gcongr
  have hU11 : U (k 11) = encodeNat w.val :=
    (update_of_ne (k.injective.ne (by decide : (11 : Fin 20) ≠ 12)) _ _).trans hT11
  have hV12 : V (k 12) = List.replicate w.val true :=
    (update_of_ne (k.injective.ne (by decide : (12 : Fin 20) ≠ 11)) _ _).trans hU12
  have hBack : update V (k 12) [] = S := by
    funext j
    by_cases h₁ : j = k 12
    · subst j
      simp only [update_self, he 12 (by decide)]
    by_cases h₂ : j = k 11
    · subst j
      simp only [V, update_of_ne h₁, update_self, he 11 (by decide)]
    simp only [V, U, T, update_of_ne h₁, update_of_ne h₂]
  have hClear1 := clear_run (k 11) U
  rw [hU11] at hClear1
  have hClear2 := clear_run (k 12) V
  rw [hV12, List.length_replicate, hBack] at hClear2
  let done (bit : Bool) := bind (clear (k 11)) fun _ => bind (clear (k 12)) fun _ => pure bit
  have hClean : Works (done bit) (B + 1 + (B + 1 + 1)) U (some (bit, S)) :=
    bind_some (q := fun _ : Unit => bind (clear (k 12)) fun _ => pure bit)
      (hClear1.mono (Nat.add_le_add_right hEncode 1))
      (bind_some (q := fun _ : Unit => pure bit)
        (hClear2.mono (Nat.add_le_add_right hWB 1)) (pure_run bit S))
  exact bind_some (q := fun _ : Unit => bind Q fun _ => bind M done) hP
    (bind_some (q := fun _ : Unit => bind M done) hQ (bind_some (q := done) hM' hClean))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
