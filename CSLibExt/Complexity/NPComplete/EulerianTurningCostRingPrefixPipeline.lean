/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingSizeTable
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingListMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Composing the ordered size-table scan with the ring edge pass

Keep the original name tables and the generated size word as read-only data for later endpoint
lookups. The edge pass consumes only an internal copy and ends with all ring edges and the total
number of vertices in their prefix. Its two loop bounds are polynomial in the original table
lengths, with no dependence on the numerical values of raw input names.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- A ring count for each compact key, in order. -/
def ringSizeValues (rows keys : List (List Bool)) : List ℕ :=
  keys.map fun q => 2 * numWordMatches q rows + 1

/-- The emitter's table is an exact serialization of the ring counts. -/
theorem ringSizeTable_eq_counts (rows keys : List (List Bool)) :
    ringSizeTable rows keys = ringCountsWord (ringSizeValues rows keys) := by
  simp only [ringSizeTable, ringCountsWord, ringSizeValues, List.flatMap_map]
  rfl

/-- The size of a unary frame table counts each mark twice and one delimiter per row. -/
theorem ringCountsWord_length (sizes : List ℕ) :
    (ringCountsWord sizes).length = 2 * sizes.sum + sizes.length := by
  induction sizes with
  | nil => rfl
  | cons m ms ih =>
    simp only [ringCountsWord, List.flatMap_cons, List.length_append, length_delimit, cnt,
      List.length_replicate, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem ringSizeValues_sum_le (rows keys : List (List Bool)) (N : ℕ)
    (hr : rows.length ≤ N) :
    (ringSizeValues rows keys).sum ≤ keys.length * (2 * N + 1) := by
  induction keys with
  | nil => simp [ringSizeValues]
  | cons q keys ih =>
    have hn : numWordMatches q rows ≤ N := (List.length_filter_le _ _).trans hr
    rw [show ringSizeValues rows (q :: keys) = (2 * numWordMatches q rows + 1) ::
      ringSizeValues rows keys from rfl, List.sum_cons, List.length_cons,
      Nat.succ_mul keys.length (2 * N + 1)]
    omega

/-- Inputs for the size scan: compact-name scratch in slot 2, occurrence table in slot 1. -/
def sizePrefixIndices : Fin 16 ↪ Fin 21 where
  toFun i := match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 1
    | _ => ⟨i.val + 1, by have := i.isLt; omega⟩
  inj' := by decide

/-- Inputs for ring emission: the internal size copy and persistent vertex/edge accumulators. -/
def ringPrefixIndices : Fin 13 ↪ Fin 21 where
  toFun i := match i.val with
    | 0 => 18
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 19
    | 12 => 20
    | _ => ⟨i.val + 1, by have := i.isLt; omega⟩
  inj' := by decide

/-- Prepare the size word and emit the complete variable-ring edge prefix. Original names and
occurrences are at slots 0 and 1; the final size word, count, and reverse rows are at 17, 19, 20. -/
noncomputable def emitRingPrefix (l : Fin 21 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 2) (l 18)) fun _ =>
    bind (makeRingSizeTable (sizePrefixIndices.trans l)) fun _ =>
      bind (move (l 5) (l 17)) fun _ =>
        bind (copy (l 17) (l 18) (l 2)) fun _ =>
          emitRingList (ringPrefixIndices.trans l)

/-- Polynomial upper bound for counting, copying, and then emitting the complete ring prefix. -/
def ringPrefixBound (N : ℕ) : ℕ :=
  let L := 2 * (N * (2 * N + 1)) + N
  let V := 3 * (N * (2 * N + 1))
  (N + 1) * ((N + 1) * (5 * N + 12) + 19 * N + 25) + 2 * N + 3 * L + 5 +
    (N + 1) * ringListStepBound V L

/-- The actual composed program retains the ordered size word for later lookups, prints all ring
edges, and returns their vertex count without changing either original name table. -/
theorem emitRingPrefix_run (l : Fin 21 ↪ K) (S : Store K) (rows keys : List (List Bool)) (N : ℕ)
    (hk : S (l 0) = keys.flatMap delimit) (hr : S (l 1) = rows.flatMap delimit)
    (hkN : (S (l 0)).length ≤ N) (hrN : (S (l 1)).length ≤ N)
    (he : ∀ i : Fin 21, 2 ≤ i.val → S (l i) = []) :
    Works (emitRingPrefix l) (ringPrefixBound N) S
      (some ((), setTwo (update S (l 17) (ringSizeTable rows keys)) (l 19) (l 20)
        (cnt true (3 * (ringSizeValues rows keys).sum))
        (bitEncode (allRingRows 0 (ringSizeValues rows keys))).reverse)) := by
  let p := sizePrefixIndices.trans l
  let r := ringPrefixIndices.trans l
  let sizes := ringSizeValues rows keys
  let word := ringSizeTable rows keys
  let L := 2 * (N * (2 * N + 1)) + N
  let V := 3 * (N * (2 * N + 1))
  let T := update S (l 2) (S (l 0))
  let A := update S (l 5) word.reverse
  let U := update S (l 17) word
  let W := update U (l 18) word
  have ne {i j : Fin 21} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hkc : keys.length ≤ N := (frameCount_le keys).trans (hk ▸ hkN)
  have hrc : rows.length ≤ N := (frameCount_le rows).trans (hr ▸ hrN)
  have hsize : sizes.sum ≤ N * (2 * N + 1) :=
    (ringSizeValues_sum_le rows keys N hrc).trans (Nat.mul_le_mul_right _ hkc)
  have hcount : sizes.length = keys.length := List.length_map _
  have hWord : word = ringCountsWord sizes := ringSizeTable_eq_counts rows keys
  have hL : word.length ≤ L := by
    rw [hWord, ringCountsWord_length, hcount]
    dsimp only [L]
    omega
  have hV : 3 * sizes.sum ≤ V := Nat.mul_le_mul_left _ hsize
  have hCopy := copy_run (l 0) (l 2) (l 18) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S (he 18 (by decide))
  rw [he 2 (by decide), List.append_nil] at hCopy
  have tp₀ : T (p 0) = keys.flatMap delimit := (update_self _ _ _).trans hk
  have tp₄ : T (p 4) = rows.flatMap delimit := (update_of_ne (ne (by decide)) _ _).trans hr
  have tpN : (T (p 0)).length ≤ N := by rw [tp₀, ← hk]; exact hkN
  have tp₄N : (T (p 4)).length ≤ N := by rw [tp₄, ← hr]; exact hrN
  have tp₁ : T (p 1) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 3 (by decide))
  have tp₂ : T (p 2) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 4 (by decide))
  have tWork (j : Fin 16) (hj : 5 ≤ j.val) : T (p j) = [] := by
    have h : ∀ j : Fin 16, 5 ≤ j.val → 6 ≤ (sizePrefixIndices j).val := by decide
    have hb := h j hj
    have hne : sizePrefixIndices j ≠ 2 := fun e => by have hh := congrArg Fin.val e; omega
    change update S (l 2) (S (l 0)) (l (sizePrefixIndices j)) = []
    rw [update_of_ne (ne hne)]
    exact he _ (by omega)
  have hMake := makeRingSizeTable_run p T rows keys N tp₀ tp₄ tpN tp₄N tp₁ tp₂ tWork
  have tp₃ : T (p 3) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 5 (by decide))
  rw [tp₃, List.append_nil] at hMake
  have hA : setTwo T (p 0) (p 3) [] word.reverse = A := by
    change update (update T (l 2) []) (l 5) word.reverse = A
    simp only [A, T, update_idem, ← he 2 (by decide), update_eq_self]
  rw [hA] at hMake
  have a₅ : A (l 5) = word.reverse := update_self _ _ _
  have a₁₇ : A (l 17) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 17 (by decide))
  have hMove := move_run (l 5) (l 17) (ne (by decide)) A
  have hU : setTwo A (l 5) (l 17) [] word = U := by
    simp only [A, U, setTwo, update_idem, ← he 5 (by decide), update_eq_self]
  rw [a₅, a₁₇, List.reverse_reverse, List.append_nil, List.length_reverse, hU] at hMove
  have u₁₇ : U (l 17) = word := update_self _ _ _
  have u₁₈ : U (l 18) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 18 (by decide))
  have u₂ : U (l 2) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 2 (by decide))
  have hCopy₂ := copy_run (l 17) (l 18) (l 2) (ne (by decide)) (ne (by decide))
    (ne (by decide)) U u₂
  rw [u₁₇, u₁₈, List.append_nil] at hCopy₂
  have w₀ : W (r 0) = ringCountsWord sizes := (update_self _ _ _).trans hWord
  have wLen : (W (r 0)).length ≤ L := by rw [w₀, ← hWord]; exact hL
  have hW (j : Fin 21) (hj : 2 ≤ j.val) (h17 : j ≠ 17) (h18 : j ≠ 18) : W (l j) = [] := by
    simp only [W, U, update_of_ne (ne h17), update_of_ne (ne h18)]
    exact he _ hj
  have wBase : W (r 4) = cnt true 0 := hW 19 (by decide) (by decide) (by decide)
  have wTmp : W (r 2) = [] := hW 3 (by decide) (by decide) (by decide)
  have wReady : CountedRingReady r W := by
    refine ⟨hW 2 (by decide) (by decide) (by decide), hW 4 (by decide) (by decide) (by decide), ?_⟩
    intro j hj hj'
    have h : ∀ j : Fin 13, 5 ≤ j.val → j.val < 12 →
        2 ≤ (ringPrefixIndices j).val ∧ ringPrefixIndices j ≠ 17 ∧ ringPrefixIndices j ≠ 18 :=
      by decide
    obtain ⟨h2, h17, h18⟩ := h j hj hj'
    exact hW _ h2 h17 h18
  have hEmit := emitRingList_run r W sizes 0 V L w₀ wLen (by simpa only [Nat.zero_add] using hV)
    wBase wTmp wReady
  have wOut : W (r 12) = [] := hW 20 (by decide) (by decide) (by decide)
  have hReset : update W (r 0) [] = U := by
    change update (update U (l 18) word) (l 18) [] = U
    rw [update_idem, ← u₁₈, update_eq_self]
  rw [wOut, List.append_nil, Nat.zero_add, hReset] at hEmit
  have hEnd := bind_some (q := fun _ => emitRingList r) hCopy₂ hEmit
  have hMid := bind_some (q := fun _ => bind (copy (l 17) (l 18) (l 2)) (fun _ => emitRingList r))
    hMove hEnd
  have hRest := bind_some (q := fun _ => bind (move (l 5) (l 17)) fun _ =>
    bind (copy (l 17) (l 18) (l 2)) (fun _ => emitRingList r)) hMake hMid
  have h := bind_some (q := fun _ => bind (makeRingSizeTable p) fun _ =>
    bind (move (l 5) (l 17)) fun _ => bind (copy (l 17) (l 18) (l 2)) (fun _ => emitRingList r))
    hCopy hRest
  refine h.mono ?_
  have hm := Nat.mul_le_mul_right (ringListStepBound V L) (Nat.add_le_add_right (hcount ▸ hkc) 1)
  change _ ≤ (N + 1) * ((N + 1) * (5 * N + 12) + 19 * N + 25) + 2 * N + 3 * L + 5 +
    (N + 1) * ringListStepBound V L
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
