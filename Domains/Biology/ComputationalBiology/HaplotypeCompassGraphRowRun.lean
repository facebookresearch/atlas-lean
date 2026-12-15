/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphRowMachine

/-! # Exact runs of the fragment row printer

A position counter is empty exactly at its position. After that column it holds a false
marker; before it, the counter holds the remaining number of true units.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitRow

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding

private def remainingPosition (position column : ℕ) : List Bool :=
  if column ≤ position then cnt true (position - column) else [false]

private def positionStep (k : K) (next : Bool → Lab) : TM2.Stmt Γ Lab Bool :=
  .peek k (fun _ o => o.isNone) <| .branch id
    (.push k (fun _ => false) (.goto fun _ => next true))
    (.peek k (fun _ o => o.getD false) <| .branch id
      (.pop k (fun v _ => v) (.goto fun _ => next false))
      (.goto fun _ => next false))

-- Either position counter is processed by the same one-step primitive.
private theorem position_step (M : Lab → TM2.Stmt Γ Lab Bool) (k : K)
    (self : Lab) (next : Bool → Lab) (hprog : M self = positionStep k next)
    (position column : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hK : S k = remainingPosition position column) :
    ∃ v', Run M 1 ⟨some self, v, S⟩
      ⟨some (next (decide (column = position))), v',
        update S k (remainingPosition position (column + 1))⟩ := by
  by_cases hlt : column < position
  · let n := position - column - 1
    have hn : position - column = n + 1 := by dsimp [n]; omega
    have hn' : position - (column + 1) = n := by dsimp [n]; omega
    have hle : column ≤ position := by omega
    have hle' : column + 1 ≤ position := by omega
    have hne : column ≠ position := by omega
    have hk : S k = true :: cnt true n := by
      simpa [remainingPosition, hle, hn, cnt_succ] using hK
    refine ⟨true, Run.single ?_⟩
    simp [hprog, positionStep, TM2.stepAux, hk, remainingPosition, hle', hn', hne]
  · by_cases heq : column = position
    · subst column
      have hk : S k = [] := by simpa [remainingPosition] using hK
      refine ⟨true, Run.single ?_⟩
      simp [hprog, positionStep, TM2.stepAux, hk, remainingPosition]
    · have hgt : position < column := by omega
      have hk : S k = [false] := by
        simpa only [remainingPosition, ite_eq_right hgt.not_ge] using hK
      have he : update S k [false] = S := by rw [← hk]; exact update_eq_self _ _
      refine ⟨false, Run.single ?_⟩
      simp [hprog, positionStep, TM2.stepAux, hk, remainingPosition, heq,
        show ¬ column + 1 ≤ position by omega, he]

private def codeAt (left right : ℕ) (same : Bool) (column : ℕ) : Fin 3 :=
  if column = left then 0 else if column = right then (if same then 0 else 1) else 2

-- Processing the left position records whether this column hits it.
private theorem left_step (same : Bool) (position column : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hA : S .A = remainingPosition position column) :
    ∃ v', Run (prog same) 1 ⟨some .left, v, S⟩
      ⟨some (.right (decide (column = position))), v',
        update S .A (remainingPosition position (column + 1))⟩ :=
  position_step (prog same) .A .left Lab.right rfl position column v S hA

-- Processing the right position selects the cell, with left-position precedence.
private theorem right_step (same hitLeft : Bool) (position column : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hB : S .B = remainingPosition position column) :
    ∃ v', Run (prog same) 1 ⟨some (.right hitLeft), v, S⟩
      ⟨some (.write (if hitLeft then 0 else if column = position then
          (if same then 0 else 1) else 2)), v',
        update S .B (remainingPosition position (column + 1))⟩ := by
  obtain ⟨v', hr⟩ := position_step (prog same) .B (.right hitLeft)
    (fun hitRight => .write (if hitLeft then 0 else if hitRight then
      (if same then 0 else 1) else 2)) rfl position column v S hB
  refine ⟨v', ?_⟩
  by_cases heq : column = position <;> simpa only [heq, decide_true, decide_false,
    ite_true, ite_false, Bool.false_eq_true] using hr

private def cellChunks (left right : ℕ) (same : Bool) : ℕ → ℕ → List Bool
  | _, 0 => []
  | column, count + 1 => cellBits (codeAt left right same column) ++
      cellChunks left right same (column + 1) count

private def rowCodes (left right : ℕ) (same : Bool) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | column, count + 1 => (codeAt left right same column).val ::
      rowCodes left right same (column + 1) count

private def encodedRow (xs : List ℕ) : List Bool :=
  (delimit (bitEncode xs)).flatMap fun b => [true, b]

private theorem doubleFrame (xs : List Bool) :
    (delimit xs).flatMap (fun b => [true, b]) =
      xs.flatMap (fun b => [true, true, true, b]) ++ [true, false] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [delimit, ih]

private theorem encodedRow_cons (code : Fin 3) (xs : List ℕ) :
    encodedRow (code.val :: xs) = cellBits code ++ encodedRow xs := by
  have he : bitEncode (code.val :: xs) = delimit (bitEncode code.val) ++ bitEncode xs := rfl
  rw [encodedRow, doubleFrame, he, List.flatMap_append]
  change cellBits code ++ (bitEncode xs).flatMap (fun b => [true, true, true, b]) ++
    [true, false] = _
  rw [List.append_assoc, ← doubleFrame]
  rfl

private theorem encodedRow_rowCodes (left right : ℕ) (same : Bool) (count : ℕ) :
    ∀ column, encodedRow (rowCodes left right same column count) =
      cellChunks left right same column count ++ [true, false] := by
  induction count with
  | zero => intro column; rfl
  | succ count ih =>
    intro column
    rw [rowCodes, encodedRow_cons, ih, cellChunks, List.append_assoc]

private theorem rowCodes_eq_ofFn (left right : ℕ) (same : Bool) (count : ℕ) :
    ∀ column, rowCodes left right same column count =
      List.ofFn (fun i : Fin count => (codeAt left right same (column + i.val)).val) := by
  induction count with
  | zero => intro column; rfl
  | succ count ih =>
    intro column
    rw [rowCodes, List.ofFn_succ, ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    congr 1
    congr 1
    simp only [Fin.val_succ]
    omega

private theorem rowCodes_zero (left right : ℕ) (same : Bool) (width : ℕ) :
    rowCodes left right same 0 width = constraintRow width ⟨left, right, same⟩ := by
  rw [rowCodes_eq_ofFn]
  have hr := List.ofFn_getElem_eq_map (List.range width)
    (fun k => (codeAt left right same k).val)
  simp only [List.length_range, List.getElem_range, Fin.cast, Nat.zero_add] at hr ⊢
  rw [hr]
  apply congrArg (List.map · (List.range width))
  funext k
  unfold codeAt
  split_ifs <;> rfl

private theorem rowChunk_eq_chunks (left right : ℕ) (same : Bool) (width : ℕ) :
    rowChunk width ⟨left, right, same⟩ =
      cellChunks left right same 0 width ++ [true, false] := by
  change encodedRow (constraintRow width ⟨left, right, same⟩) = _
  rw [← rowCodes_zero, encodedRow_rowCodes]

-- One complete column iteration consists of four actual machine steps.
private theorem column_step (same : Bool) (left right column count : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hC : S .C = cnt true (count + 1))
    (hA : S .A = remainingPosition left column)
    (hB : S .B = remainingPosition right column) :
    ∃ v' S', Run (prog same) 4 ⟨some .column, v, S⟩ ⟨some .column, v', S'⟩ ∧
      S' .C = cnt true count ∧ S' .A = remainingPosition left (column + 1) ∧
      S' .B = remainingPosition right (column + 1) ∧
      S' .Z = (cellBits (codeAt left right same column)).reverse ++ S .Z ∧
      ∀ k, k ≠ .A → k ≠ .B → k ≠ .C → k ≠ .Z → S' k = S k := by
  let S1 := update S .C (cnt true count)
  have r0 := decr_run_pos (M := prog same) (self := Lab.column)
    (ifZero := Lab.cleanA) (ifPos := Lab.left) (k := K.C) (x := true)
    (r := cnt true count) (S := S) rfl v (by simpa only [cnt_succ] using hC)
  obtain ⟨v1, r1⟩ := left_step same left column true S1 (by simpa [S1] using hA)
  let S2 := update S1 .A (remainingPosition left (column + 1))
  obtain ⟨v2, r2⟩ := right_step same (decide (column = left)) right column v1 S2
    (by simpa [S2, S1] using hB)
  let S3 := update S2 .B (remainingPosition right (column + 1))
  have hcode : (if decide (column = left) then (0 : Fin 3) else
      if column = right then (if same then 0 else 1) else 2) =
        codeAt left right same column := by
    by_cases heq : column = left <;> simp [codeAt, heq]
  rw [hcode] at r2
  have r3 := emit_run (M := prog same) (self := Lab.write (codeAt left right same column))
    (next := Lab.column) (k := K.Z) (xs := cellBits (codeAt left right same column))
    rfl v2 S3
  let S4 := update S3 .Z ((cellBits (codeAt left right same column)).reverse ++ S3 .Z)
  refine ⟨v2, S4, (((r0.trans r1).trans r2).trans r3).of_eq (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · simp [S4, S3, S2, S1]
  · simp [S4, S3, S2]
  · simp [S4, S3]
  · simp [S4, S3, S2, S1]
  · intro k hka hkb hkc hkz
    simp [S4, S3, S2, S1, hka, hkb, hkc, hkz]

-- Traversing the remaining columns is linear in their number and preserves unrelated stacks.
private theorem column_loop (same : Bool) (left right count : ℕ) :
    ∀ (column : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
      S .C = cnt true count → S .A = remainingPosition left column →
      S .B = remainingPosition right column →
      ∃ S', Run (prog same) (4 * count + 1) ⟨some .column, v, S⟩
          ⟨some .cleanA, false, S'⟩ ∧ S' .C = [] ∧
        S' .A = remainingPosition left (column + count) ∧
        S' .B = remainingPosition right (column + count) ∧
        S' .Z = (cellChunks left right same column count).reverse ++ S .Z ∧
        ∀ k, k ≠ .A → k ≠ .B → k ≠ .C → k ≠ .Z → S' k = S k := by
  induction count with
  | zero =>
    intro column v S hC hA hB
    refine ⟨S, decr_run_zero (M := prog same) (self := Lab.column)
      (ifZero := Lab.cleanA) (ifPos := Lab.left) (k := K.C) (S := S) rfl v hC,
      hC, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.add_zero] using hA
    · simpa only [Nat.add_zero] using hB
    · simp only [cellChunks, List.reverse_nil, List.nil_append]
    · intro k _ _ _ _
      rfl
  | succ count ih =>
    intro column v S hC hA hB
    obtain ⟨v1, T, rt, htC, htA, htB, htZ, ht⟩ :=
      column_step same left right column count v S hC hA hB
    obtain ⟨U, ru, huC, huA, huB, huZ, hu⟩ := ih (column + 1) v1 T htC htA htB
    have hi : column + 1 + count = column + (count + 1) := by omega
    refine ⟨U, (rt.trans ru).of_eq (by omega), huC, ?_, ?_, ?_, ?_⟩
    · simpa only [hi] using huA
    · simpa only [hi] using huB
    · rw [huZ, htZ]
      simp only [cellChunks, List.reverse_append, List.append_assoc]
    · intro k hka hkb hkc hkz
      exact (hu k hka hkb hkc hkz).trans (ht k hka hkb hkc hkz)

-- An empty-width row still emits its canonical enclosing delimiter and restores its counters.
theorem run_empty_width (same : Bool) (left right : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hW : S .W = []) (hL : S .L = cnt true left)
    (hR : S .R = cnt true right) (hT : S .T = [])
    (hA : S .A = []) (hB : S .B = []) (hC : S .C = []) :
    Run (prog same) (3 * left + 3 * right + 10) ⟨some .copyL, v, S⟩
      ⟨some .done, false, update S .Z ([false, true] ++ S .Z)⟩ := by
  let S1 := update S .A (cnt true left)
  have r1 : Run (prog same) (2 * left + 2) ⟨some .copyL, v, S⟩
      ⟨some .copyR, false, S1⟩ := by
    exact copy_run (M := prog same)
      (a := K.L) (c := K.A) (t := K.T) (ua := true) (uc := true) (ut := true)
      (l₁ := Lab.copyL) (l₂ := Lab.restoreL) (next := Lab.copyR)
      rfl rfl (by decide) (by decide) (by decide) left 0 v S hL hA hT
  let S2 := update S1 .B (cnt true right)
  have r2 : Run (prog same) (2 * right + 2) ⟨some .copyR, false, S1⟩
      ⟨some .copyW, false, S2⟩ := by
    exact copy_run (M := prog same)
      (a := K.R) (c := K.B) (t := K.T) (ua := true) (uc := true) (ut := true)
      (l₁ := Lab.copyR) (l₂ := Lab.restoreR) (next := Lab.copyW)
      rfl rfl (by decide) (by decide) (by decide) right 0 false S1
      (by simpa [S1] using hR) (by simpa [S1] using hB) (by simpa [S1] using hT)
  let S3 := update S2 .C []
  have r3 : Run (prog same) 2 ⟨some .copyW, false, S2⟩
      ⟨some .column, false, S3⟩ := by
    exact copy_run (M := prog same)
      (a := K.W) (c := K.C) (t := K.T) (ua := true) (uc := true) (ut := true)
      (l₁ := Lab.copyW) (l₂ := Lab.restoreW) (next := Lab.column)
      rfl rfl (by decide) (by decide) (by decide) 0 0 false S2
      (by simpa [S2, S1] using hW) (by simpa [S2, S1] using hC)
      (by simpa [S2, S1] using hT)
  have r4 := decr_run_zero (M := prog same) (self := Lab.column)
    (ifZero := Lab.cleanA) (ifPos := Lab.left) (k := K.C) (S := S3)
    rfl false (by simp [S3])
  let S4 := update S3 .A []
  have r5 : Run (prog same) (left + 1) ⟨some .cleanA, false, S3⟩
      ⟨some .cleanB, false, S4⟩ := by
    exact xfer_run (M := prog same)
      (self := Lab.cleanA) (next := Lab.cleanB) (k := K.A) (ps := [])
      rfl (by simp [List.NodupKeys]) (by simp) true left false S3 (by simp [S3, S2, S1])
  let S5 := update S4 .B []
  have r6 : Run (prog same) (right + 1) ⟨some .cleanB, false, S4⟩
      ⟨some .finish, false, S5⟩ := by
    exact xfer_run (M := prog same)
      (self := Lab.cleanB) (next := Lab.finish) (k := K.B) (ps := [])
      rfl (by simp [List.NodupKeys]) (by simp) true right false S4 (by simp [S4, S3, S2, S1])
  have hs : S5 = S := by
    funext k
    cases k <;> simp [S5, S4, S3, S2, S1, hA, hB, hC]
  have r7 := emit_run (M := prog same) (self := Lab.finish) (next := Lab.done)
    (k := K.Z) (xs := [true, false]) rfl false S5
  have total := (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7
  rw [hs] at total
  exact total.of_eq (by omega)

private def copied (S : ∀ k, List (Γ k)) (left right width : ℕ) : ∀ k, List (Γ k) :=
  update (update (update S .A (cnt true left)) .B (cnt true right)) .C (cnt true width)

private theorem copy_primary (same : Bool) (left right width : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hW : S .W = cnt true width) (hL : S .L = cnt true left)
    (hR : S .R = cnt true right) (hT : S .T = [])
    (hA : S .A = []) (hB : S .B = []) (hC : S .C = []) :
    Run (prog same) (2 * left + 2 * right + 2 * width + 6) ⟨some .copyL, v, S⟩
      ⟨some .column, false, copied S left right width⟩ := by
  let S1 := update S .A (cnt true left)
  have r1 : Run (prog same) (2 * left + 2) ⟨some .copyL, v, S⟩
      ⟨some .copyR, false, S1⟩ := by
    exact copy_run (M := prog same) (a := K.L) (c := K.A) (t := K.T)
      (ua := true) (uc := true) (ut := true) (l₁ := Lab.copyL)
      (l₂ := Lab.restoreL) (next := Lab.copyR) rfl rfl
      (by decide) (by decide) (by decide) left 0 v S hL hA hT
  let S2 := update S1 .B (cnt true right)
  have r2 : Run (prog same) (2 * right + 2) ⟨some .copyR, false, S1⟩
      ⟨some .copyW, false, S2⟩ := by
    exact copy_run (M := prog same) (a := K.R) (c := K.B) (t := K.T)
      (ua := true) (uc := true) (ut := true) (l₁ := Lab.copyR)
      (l₂ := Lab.restoreR) (next := Lab.copyW) rfl rfl
      (by decide) (by decide) (by decide) right 0 false S1
      (by simpa [S1] using hR) (by simpa [S1] using hB) (by simpa [S1] using hT)
  have r3 : Run (prog same) (2 * width + 2) ⟨some .copyW, false, S2⟩
      ⟨some .column, false, copied S left right width⟩ := by
    exact copy_run (M := prog same) (a := K.W) (c := K.C) (t := K.T)
      (ua := true) (uc := true) (ut := true) (l₁ := Lab.copyW)
      (l₂ := Lab.restoreW) (next := Lab.column) rfl rfl
      (by decide) (by decide) (by decide) width 0 false S2
      (by simpa [S2, S1] using hW) (by simpa [S2, S1] using hC)
      (by simpa [S2, S1] using hT)
  exact ((r1.trans r2).trans r3).of_eq (by omega)

private theorem clear_remaining (M : Lab → TM2.Stmt Γ Lab Bool) (k : K) (self next : Lab)
    (hprog : M self = decr k next self) (position column : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hK : S k = remainingPosition position column) :
    Run M ((remainingPosition position column).length + 1) ⟨some self, v, S⟩
      ⟨some next, false, update S k []⟩ := by
  have hp : M self = xfer k [] self next := hprog
  by_cases hle : column ≤ position
  · have hk : S k = cnt true (position - column) := by
      simpa only [remainingPosition, ite_eq_left hle] using hK
    have hl : (remainingPosition position column).length = position - column := by
      simp [remainingPosition, hle]
    rw [hl]
    exact xfer_run hp (by simp [List.NodupKeys]) (by simp)
      true (position - column) v S hk
  · have hk : S k = cnt false 1 := by
      change S k = [false]
      simpa only [remainingPosition, ite_eq_right hle] using hK
    have hl : (remainingPosition position column).length = 1 := by
      simp [remainingPosition, hle]
    rw [hl]
    exact xfer_run hp (by simp [List.NodupKeys]) (by simp) false 1 v S hk

private theorem remainingPosition_length_le (position column : ℕ) :
    (remainingPosition position column).length ≤ position + 1 := by
  by_cases hle : column ≤ position
  · simp only [remainingPosition, ite_eq_left hle, cnt_length]
    omega
  · simp only [remainingPosition, ite_eq_right hle, List.length_singleton]
    omega

/-- The actual finite-state row printer restores its primary counters, clears scratch, and
prints the canonical row chunk in a linear number of steps. Positions may lie outside the
width or coincide; left-position precedence agrees with the existing row encoding. -/
theorem run (same : Bool) (width left right : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hW : S .W = cnt true width) (hL : S .L = cnt true left)
    (hR : S .R = cnt true right) (hT : S .T = [])
    (hA : S .A = []) (hB : S .B = []) (hC : S .C = []) :
    RunLe (prog same) (3 * left + 3 * right + 6 * width + 12) ⟨some .copyL, v, S⟩
      ⟨some .done, false,
        update S .Z ((rowChunk width ⟨left, right, same⟩).reverse ++ S .Z)⟩ := by
  let S0 := copied S left right width
  have r0 := copy_primary same left right width v S hW hL hR hT hA hB hC
  obtain ⟨T, r1, htC, htA, htB, htZ, ht⟩ := column_loop same left right width 0 false S0
    (by simp [S0, copied]) (by simp [S0, copied, remainingPosition])
    (by simp [S0, copied, remainingPosition])
  let U := update T .A []
  have r2 := clear_remaining (prog same) .A .cleanA .cleanB rfl left width false T
    (by simpa only [Nat.zero_add] using htA)
  let V := update U .B []
  have r3 := clear_remaining (prog same) .B .cleanB .finish rfl right width false U
    (by simpa [U] using htB)
  have r4 := emit_run (M := prog same) (self := Lab.finish) (next := Lab.done)
    (k := K.Z) (xs := [true, false]) rfl false V
  have hsame (k : K) (hka : k ≠ .A) (hkb : k ≠ .B) (hkc : k ≠ .C) (hkz : k ≠ .Z) :
      T k = S k :=
    (ht k hka hkb hkc hkz).trans (by simp [S0, copied, hka, hkb, hkc])
  have hout : update V .Z ([true, false].reverse ++ V .Z) =
      update S .Z ((rowChunk width ⟨left, right, same⟩).reverse ++ S .Z) := by
    funext k
    cases k with
    | W => simpa [V, U] using hsame K.W (by decide) (by decide) (by decide) (by decide)
    | L => simpa [V, U] using hsame K.L (by decide) (by decide) (by decide) (by decide)
    | R => simpa [V, U] using hsame K.R (by decide) (by decide) (by decide) (by decide)
    | T => simpa [V, U] using hsame K.T (by decide) (by decide) (by decide) (by decide)
    | A => simp [V, U, hA]
    | B => simp [V, hB]
    | C => simp [V, U, htC, hC]
    | Z => simp [V, U, htZ, S0, copied, rowChunk_eq_chunks, List.reverse_append]
  have total := ((((r0.trans r1).trans r2).trans r3).trans r4)
  rw [hout] at total
  refine ⟨_, ?_, total⟩
  have hl := remainingPosition_length_le left width
  have hr := remainingPosition_length_le right width
  omega

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitRow
