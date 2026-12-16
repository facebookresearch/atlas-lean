/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceStream
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackStateFrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# The bounded scan producing all clause terminal labels

The earlier-name accumulator grows by no more than the frame just consumed. This invariant
bounds the work of every subsequent exact metadata lookup. Each visit emits two unary endpoint
frames. The graph's edge printer can then process the labels without revisiting input names.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

private theorem literal_word (lit : ℕ × Bool) :
    bitEncode lit = delimit (encodeNat lit.1) ++ [lit.2] := by cases lit; rfl

private theorem frame_literal_length (lit : ℕ × Bool) :
    (delimit (encodeNat lit.1)).length ≤ (delimit (bitEncode lit)).length := by
  simp only [literal_word, length_delimit, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem label_fragment_length (keys before : List (List Bool)) (sizes : List ℕ)
    (lit : ℕ × Bool) (N M : ℕ) (hk : encodeNat lit.1 ∈ keys) (hsize : sizes.length = keys.length)
    (hb : (before.flatMap delimit).length ≤ N) (hm : (ringCountsWord sizes).length ≤ M) :
    (labeledLiteralWord keys before sizes lit).length ≤ 16 * M + 32 * N + 22 := by
  let k := keys.idxOf (encodeNat lit.1)
  have hki : k < sizes.length := hsize.symm ▸ List.idxOf_lt_length_of_mem hk
  let m := sizes[k]
  let b := 3 * (sizes.take k).sum
  let r := numWordMatches (encodeNat lit.1) before
  have hM : 2 * sizes.sum + sizes.length ≤ M := by rwa [ringCountsWord_length] at hm
  have hs : sizes.take k ++ m :: sizes.drop (k + 1) = sizes := by
    rw [← List.drop_eq_getElem_cons hki, List.take_append_drop]
  have hS := congrArg List.sum hs
  rw [List.sum_append, List.sum_cons] at hS
  have hb' : b ≤ 3 * M := by dsimp only [b]; omega
  have hm' : m ≤ M := by omega
  have hr : r ≤ N := (List.length_filter_le _ _).trans ((frameCount_le before).trans hb)
  have ha (j : Fin 2) (p : Bool) :
      terminalLabel b m (clauseSlotNumber r lit.2 j) p ≤ 4 * M + 8 * N + 5 := by
    let s := clauseSlotNumber r lit.2 j
    have hslot : s ≤ 4 * N + 2 := by
      have h := j.isLt
      dsimp only [s, clauseSlotNumber]
      split <;> omega
    have hp : p.toNat ≤ 1 := by cases p <;> decide
    change terminalLabel b m s p ≤ _
    unfold terminalLabel
    split <;> omega
  unfold labeledLiteralWord
  change (occurrenceWord b (sizes[k]?.getD 0) r lit.2).length ≤ _
  rw [List.getElem?_eq_getElem hki]
  change (occurrenceWord b m r lit.2).length ≤ _
  simp only [occurrenceWord, terminalPairWord, List.length_append, length_delimit,
    cnt, List.length_replicate]
  have h₀ := ha 0 lit.2
  have h₁ := ha 1 (!lit.2)
  omega

-- This version also records the frame outside the entire literal-scan layout.
theorem labelLiteralStream_framed_run (l : Fin 27 ↪ K) (S : Store K) (ls : List (ℕ × Bool))
    (keys before : List (List Bool)) (sizes : List ℕ) (N M : ℕ)
    (hk : ∀ lit ∈ ls, encodeNat lit.1 ∈ keys) (hSize : sizes.length = keys.length)
    (h₀ : S (l 0) = (ls.map bitEncode).flatMap delimit)
    (h₄ : S (l 4) = keys.flatMap delimit) (h₅ : S (l 5) = ringCountsWord sizes)
    (h₆ : S (l 6) = before.flatMap delimit) (hN : (S (l 0)).length + (S (l 6)).length ≤ N)
    (hn₄ : (S (l 4)).length ≤ N) (hn₅ : (S (l 5)).length ≤ M)
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (he : ∀ i : Fin 27, 7 ≤ i.val → S (l i) = []) :
    ∃ T, Works (labelLiteralStream l) ((N + 1) * labelLiteralStepBound N M) S (some ((), T)) ∧
      T (l 0) = [] ∧ T (l 1) = [] ∧ T (l 2) = [] ∧
      T (l 3) = (labeledStreamWord keys sizes before ls).reverse ++ S (l 3) ∧
      T (l 6) = visitedNameWord before ls ∧
      (∀ i : Fin 27, 4 ≤ i.val → i ≠ 6 → T (l i) = S (l i)) ∧
      (∀ k, k ∉ Set.range l → T k = S k) := by
  let p := (Fin.castLEEmb (by decide : 4 ≤ 27)).trans l
  let q := labelStreamIndices.trans l
  let rows := ls.map bitEncode
  let next (before : List (List Bool)) (w : List Bool) :=
    ((bitDecode (α := ℕ × Bool) w).map fun lit => encodeNat lit.1 :: before).getD before
  let output (before : List (List Bool)) (w : List Bool) :=
    ((bitDecode (α := ℕ × Bool) w).map (labeledLiteralWord keys before sizes)).getD []
  let ok (before frames : List (List Bool)) :=
    (∀ w ∈ frames, ∃ lit : ℕ × Bool, w = bitEncode lit ∧ encodeNat lit.1 ∈ keys) ∧
    (frames.flatMap delimit).length + (before.flatMap delimit).length ≤ N
  let safe (T : Store K) := T (l 4) = keys.flatMap delimit ∧ T (l 5) = ringCountsWord sizes ∧
    ∀ i : Fin 27, 7 ≤ i.val → T (l i) = []
  have outside (i : Fin 27) (hi : 4 ≤ i.val) : l i ∉ Set.range p := by
    rintro ⟨j, he⟩
    have h := congrArg (fun k : Fin 27 => k.val) (l.injective he)
    change j.val = i.val at h
    have hj := j.isLt
    omega
  have ne {i j : Fin 27} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have stable (A T : Store K) (h : ∀ k, k ∉ Set.range p → k ≠ l 6 → T k = A k) :
      safe A → safe T := by
    rintro ⟨ha, hb, hc⟩
    refine ⟨(h _ (outside 4 (by decide)) (ne (by decide))).trans ha,
      (h _ (outside 5 (by decide)) (ne (by decide))).trans hb, fun i hi => ?_⟩
    have hn : l i ≠ l 6 := ne (fun e => by have h := congrArg Fin.val e; omega)
    exact (h _ (outside i (by omega)) hn).trans (hc i hi)
  have init : ok before rows := by
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨lit, h, rfl⟩ := List.mem_map.mp hw
      exact ⟨lit, rfl, hk lit h⟩
    · rw [← h₀, ← h₆]
      exact hN
  have hnext (a : List (List Bool)) (w : List Bool) (ws : List (List Bool)) (h : ok a (w :: ws)) :
      ok (next a w) ws := by
    obtain ⟨lit, rfl, _⟩ := h.1 w List.mem_cons_self
    refine ⟨fun z hz => h.1 z (List.mem_cons_of_mem _ hz), ?_⟩
    have hlen := h.2
    simp only [List.flatMap_cons, List.length_append] at hlen
    simp only [next, bitDecode_bitEncode, Option.map_some, Option.getD_some, List.flatMap_cons,
      List.length_append]
    have he := frame_literal_length lit
    omega
  have hCall (a : List (List Bool)) (w : List Bool) (ws : List (List Bool)) (T : Store K)
      (ha : ok a (w :: ws)) (ht : safe T) (hw : T (p 1) = w) (hs : T (l 6) = a.flatMap delimit) :
      Works (labelOccurrence q) (labelOccurrenceBound N M) T
        (some ((), setTwo T (p 1) (l 6) (output a w) ((next a w).flatMap delimit))) := by
    obtain ⟨lit, rfl, hk⟩ := ha.1 w List.mem_cons_self
    have hN' := ha.2
    simp only [List.flatMap_cons, List.length_append, length_delimit] at hN'
    have ht₇ (i : Fin 24) (hi : 5 ≤ i.val) : T (q i) = [] := by
      have h : ∀ i : Fin 24, 5 ≤ i.val → 7 ≤ (labelStreamIndices i).val := by decide
      exact ht.2.2 _ (h i hi)
    have ht₄ : (T (q 2)).length ≤ N := by rw [show T (q 2) = _ from ht.1, ← h₄]; exact hn₄
    have ht₅ : (T (q 3)).length ≤ M := by rw [show T (q 3) = _ from ht.2.1, ← h₅]; exact hn₅
    have hLit : (T (q 0)).length ≤ N := by
      change (T (p 1)).length ≤ N
      rw [hw]
      omega
    have hPrev : (T (q 4)).length ≤ N := by
      change (T (l 6)).length ≤ N
      rw [hs]
      omega
    have hInput : T (q 0) = bitEncode (lit.1, lit.2) := hw
    have h := labelOccurrence_run q T lit.1 lit.2 keys a sizes N M hk hSize
      hInput (ht.2.2 7 (by decide)) ht.1 ht.2.1 hs hLit ht₄ ht₅ hPrev ht₇
    have hk' : keys.idxOf (encodeNat lit.1) < sizes.length :=
      hSize.symm ▸ List.idxOf_lt_length_of_mem hk
    have h0 : q 0 = p 1 := rfl
    have h4 : q 4 = l 6 := rfl
    dsimp only at h
    rw [h0, h4, hs] at h
    simp only [output, next, bitDecode_bitEncode, Option.map_some, Option.getD_some,
      labeledLiteralWord, List.getElem?_eq_getElem hk', List.flatMap_cons]
    exact h
  have hFrag (a : List (List Bool)) (w : List Bool) (ws : List (List Bool)) (h : ok a (w :: ws)) :
      (output a w).length ≤ 16 * M + 32 * N + 22 := by
    obtain ⟨lit, rfl, hl⟩ := h.1 w List.mem_cons_self
    simp only [output, bitDecode_bitEncode, Option.map_some, Option.getD_some]
    have hLen : (a.flatMap delimit).length ≤ N := by have := h.2; omega
    exact label_fragment_length keys a sizes lit N M hl hSize hLen (h₅ ▸ hn₅)
  have hSrc : (S (p 0)).length ≤ N := by
    change (S (l 0)).length ≤ N
    omega
  obtain ⟨T, hRun, ht₀, ht₁, ht₂, ht₃, ht₆, hRest⟩ :=
    mapFrames_state_run p (l 6) (outside 6 (by decide))
      (labelOccurrence q) (fun a => a.flatMap delimit) next output ok safe stable hnext
      (labelOccurrenceBound N M) N (16 * M + 32 * N + 22) hCall hFrag rows before S
      init ⟨h₄, h₅, he⟩ h₆ h₀ hSrc h₁ h₂
  have hWord (ls : List (ℕ × Bool)) (before : List (List Bool)) :
      statefulFrameWord output next before (ls.map bitEncode) =
        labeledStreamWord keys sizes before ls := by
    induction ls generalizing before with
    | nil => rfl
    | cons lit ls ih =>
      simp only [List.map_cons, statefulFrameWord, output, next, bitDecode_bitEncode,
        Option.map_some, Option.getD_some, labeledStreamWord, ih]
  have hVisited (ls : List (ℕ × Bool)) (before : List (List Bool)) :
      (ls.map bitEncode).foldl next before =
        (ls.map fun lit => encodeNat lit.1).reverse ++ before := by
    induction ls generalizing before with
    | nil => rfl
    | cons lit ls ih =>
      simp only [List.map_cons, List.foldl_cons, next, bitDecode_bitEncode, Option.map_some,
        Option.getD_some, List.reverse_cons, List.append_assoc, List.singleton_append, ih]
  have htOut : T (l 3) = (labeledStreamWord keys sizes before ls).reverse ++ S (l 3) := by
    change T (l 3) = (statefulFrameWord output next before rows).reverse ++ S (l 3) at ht₃
    rw [show statefulFrameWord output next before rows = _ from hWord ls before] at ht₃
    exact ht₃
  have htState : T (l 6) = visitedNameWord before ls := by
    rw [ht₆, hVisited ls before]
    rfl
  have hLen : rows.length ≤ N := (frameCount_le rows).trans (h₀ ▸ hSrc)
  have hOutside (k : K) (hk : k ∉ Set.range l) : T k = S k := by
    apply hRest k
    · rintro ⟨i, hi⟩
      exact hk ⟨Fin.castLE (by decide : 4 ≤ 27) i, hi⟩
    · exact fun h => hk ⟨6, h.symm⟩
  refine ⟨T, hRun.mono ?_, ht₀, ht₁, ht₂, htOut, htState,
    (fun i hi h => hRest _ (outside i hi) (ne h)), hOutside⟩
  have hh : N + labelOccurrenceBound N M + (16 * M + 32 * N + 22) + 6 =
      labelLiteralStepBound N M := by
    unfold labelLiteralStepBound
    omega
  rw [hh]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hLen 1)

-- The literal scan emits all endpoint pairs and preserves the two read-only input tables.
theorem labelLiteralStream_run (l : Fin 27 ↪ K) (S : Store K) (ls : List (ℕ × Bool))
    (keys before : List (List Bool)) (sizes : List ℕ) (N M : ℕ)
    (hk : ∀ lit ∈ ls, encodeNat lit.1 ∈ keys) (hSize : sizes.length = keys.length)
    (h₀ : S (l 0) = (ls.map bitEncode).flatMap delimit)
    (h₄ : S (l 4) = keys.flatMap delimit) (h₅ : S (l 5) = ringCountsWord sizes)
    (h₆ : S (l 6) = before.flatMap delimit) (hN : (S (l 0)).length + (S (l 6)).length ≤ N)
    (hn₄ : (S (l 4)).length ≤ N) (hn₅ : (S (l 5)).length ≤ M)
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (he : ∀ i : Fin 27, 7 ≤ i.val → S (l i) = []) :
    ∃ T, Works (labelLiteralStream l) ((N + 1) * labelLiteralStepBound N M) S (some ((), T)) ∧
      T (l 0) = [] ∧ T (l 1) = [] ∧ T (l 2) = [] ∧
      T (l 3) = (labeledStreamWord keys sizes before ls).reverse ++ S (l 3) ∧
      T (l 6) = visitedNameWord before ls ∧
      (∀ i : Fin 27, 4 ≤ i.val → i ≠ 6 → T (l i) = S (l i)) := by
  obtain ⟨T, hr, ht₀, ht₁, ht₂, hout, hstate, hframe, _⟩ :=
    labelLiteralStream_framed_run l S ls keys before sizes N M hk hSize h₀ h₄ h₅ h₆
      hN hn₄ hn₅ h₁ h₂ he
  exact ⟨T, hr, ht₀, ht₁, ht₂, hout, hstate, hframe⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
