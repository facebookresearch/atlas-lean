/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Engine

/-!
# Runs of the pair-table machine

The behavior of `tick1` on a partner loop, a pivot, a row and a list of rows, with no
assumption on the lengths of the rows or of the table; the flag `bad` records every mismatch.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

theorem tick1_fin (R I M V F B bd bad fuel) :
    tick1 ⟨R, I, M, V, F, B, bd, bad, true, fuel⟩ = ⟨R, I, M, V, F, B, bd, bad, true, fuel⟩ := by
  simp [tick1, nRowsR, nInner, nMemo, nPv, nTabF, nTabB, nBuild, nBad, nFin, c1, c2, c3, c4, c5]

theorem tick1_c1 (R I M V F B bd bad fuel) (a b : E) :
    tick1 ⟨R, b :: I, M, a :: V, F, B, bd, bad, false, fuel⟩ =
      ⟨R, I, M ++ [b], a :: V, if bd then F else F.tail,
        B ++ [if bd then mkCell a b M.isEmpty else updCell a b (F.headD blank)], bd,
        bad || (!bd && F.isEmpty), false, fuel⟩ := by
  cases bd <;> simp [tick1, nRowsR, nInner, nMemo, nPv, nTabF, nTabB, nBuild, nBad, nFin, c1, c2,
    c3, c4, c5, stCell, eDef]

theorem tick1_c2 (R M V F B bd bad fuel) (a : E) :
    tick1 ⟨R, [], M, a :: V, F, B, bd, bad, false, fuel⟩ =
      ⟨R, M.tail, [], [], F, B, bd, bad, false, fuel⟩ := by
  simp [tick1, nRowsR, nInner, nMemo, nPv, nTabF, nTabB, nBuild, nBad, nFin, c1, c2, c4, c5]

theorem tick1_c3 (R I M F B bd bad fuel) (b : E) :
    tick1 ⟨R, b :: I, M, [], F, B, bd, bad, false, fuel⟩ =
      ⟨R, b :: I, M, [b], F, B, bd, bad, false, fuel⟩ := by
  simp [tick1, nRowsR, nInner, nMemo, nPv, nTabF, nTabB, nBuild, nBad, nFin, c1, c2, c3, c4, c5,
    eDef]

theorem tick1_c4 (R M F B bd bad fuel) (r : List E) :
    tick1 ⟨r :: R, [], M, [], F, B, bd, bad, false, fuel⟩ =
      ⟨R, r, [], [], B, [], false, bad || !F.isEmpty, false, fuel⟩ := by
  simp [tick1, nRowsR, nInner, nMemo, nPv, nTabF, nTabB, nBuild, nBad, nFin, c1, c2, c4, c5]

theorem tick1_c5 (M F B bd bad fuel) :
    tick1 ⟨[], [], M, [], F, B, bd, bad, false, fuel⟩ =
      ⟨[], [], M, [], B, [], bd, bad || !F.isEmpty, true, fuel⟩ := by
  simp [tick1, nRowsR, nInner, nMemo, nPv, nTabF, nTabB, nBuild, nBad, nFin, c1, c2, c3, c4, c5]

/-- The partner loop of the pivot `a` over the partners `bs`, with `M` the partners already seen:
the rest of the old table, the new cells and whether the old table ran out. -/
def partnerRun (bd : Bool) (a : E) : List E → List E → List Cell → List Cell × List Cell × Bool
  | [], _, F => (F, [], false)
  | b :: bs, M, F =>
    let r := partnerRun bd a bs (M ++ [b]) (if bd then F else F.tail)
    (r.1, (if bd then mkCell a b M.isEmpty else updCell a b (F.headD blank)) :: r.2.1,
      (!bd && F.isEmpty) || r.2.2)

theorem run_partner (R : List (List E)) (V : List E) (bd : Bool)
    (fuel : RawBits) (a : E) (bs : List E) :
    ∀ (M : List E) (F B : List Cell) (bad : Bool),
    tick1^[bs.length] ⟨R, bs, M, a :: V, F, B, bd, bad, false, fuel⟩ =
      ⟨R, [], M ++ bs, a :: V, (partnerRun bd a bs M F).1, B ++ (partnerRun bd a bs M F).2.1, bd,
        bad || (partnerRun bd a bs M F).2.2, false, fuel⟩ := by
  induction bs with
  | nil => intro M F B bad; simp [partnerRun]
  | cons b bs ih =>
    intro M F B bad
    rw [List.length_cons, Function.iterate_succ_apply, tick1_c1, ih]
    simp only [partnerRun, List.append_assoc, List.singleton_append, Bool.or_assoc]

theorem run_pivot (R : List (List E)) (B : List Cell) (bd bad : Bool) (fuel : RawBits)
    (a : E) (t : List E) (F : List Cell) :
    tick1^[t.length + 3] ⟨R, a :: t, [], [], F, B, bd, bad, false, fuel⟩ =
      ⟨R, t, [], [], (partnerRun bd a (a :: t) [] F).1, B ++ (partnerRun bd a (a :: t) [] F).2.1,
        bd, bad || (partnerRun bd a (a :: t) [] F).2.2, false, fuel⟩ := by
  have h : t.length + 3 = ((a :: t).length + 1) + 1 := by simp
  rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply, tick1_c3, run_partner,
    tick1_c2]
  simp

/-- The pivots of a row, over the table. -/
def rowRun (bd : Bool) : List E → List Cell → List Cell × List Cell × Bool
  | [], F => (F, [], false)
  | a :: t, F =>
    let r1 := partnerRun bd a (a :: t) [] F
    let r2 := rowRun bd t r1.1
    (r2.1, r1.2.1 ++ r2.2.1, r1.2.2 || r2.2.2)

/-- The number of steps of a row. -/
def rowTicks : List E → ℕ
  | [] => 0
  | _ :: t => rowTicks t + (t.length + 3)

theorem run_row (R : List (List E)) (bd : Bool) (fuel : RawBits) (u : List E) :
    ∀ (F B : List Cell) (bad : Bool),
    tick1^[rowTicks u] ⟨R, u, [], [], F, B, bd, bad, false, fuel⟩ =
      ⟨R, [], [], [], (rowRun bd u F).1, B ++ (rowRun bd u F).2.1, bd,
        bad || (rowRun bd u F).2.2, false, fuel⟩ := by
  induction u with
  | nil => intro F B bad; simp [rowTicks, rowRun]
  | cons a t ih =>
    intro F B bad
    rw [rowTicks, Function.iterate_add_apply, run_pivot, ih]
    simp only [rowRun, List.append_assoc, Bool.or_assoc]

/-- All rows: the final table and whether any mismatch occurred. The first row (`bd`) builds the
table, the others update it. -/
def loopRun (bd : Bool) : List (List E) → List E → List Cell → List Cell × Bool
  | [], u, F =>
    let x := rowRun bd u F
    (x.2.1, x.2.2 || !x.1.isEmpty)
  | r :: R, u, F =>
    let x := rowRun bd u F
    let y := loopRun false R r x.2.1
    (y.1, x.2.2 || !x.1.isEmpty || y.2)

/-- The number of steps of all rows. -/
def loopTicks : List (List E) → List E → ℕ
  | [], u => rowTicks u + 1
  | r :: R, u => loopTicks R r + (rowTicks u + 1)

theorem run_loop (fuel : RawBits) (R : List (List E)) :
    ∀ (u : List E) (F : List Cell) (bd bad : Bool),
    tick1^[loopTicks R u] ⟨R, u, [], [], F, [], bd, bad, false, fuel⟩ =
      ⟨[], [], [], [], (loopRun bd R u F).1, [], R.isEmpty && bd,
        bad || (loopRun bd R u F).2, true, fuel⟩ := by
  induction R with
  | nil =>
    intro u F bd bad
    rw [loopTicks, Function.iterate_succ_apply', run_row, tick1_c5]
    simp [loopRun, Bool.or_assoc]
  | cons r R ih =>
    intro u F bd bad
    rw [loopTicks, Function.iterate_add_apply, Function.iterate_succ_apply', run_row, tick1_c4,
      ih]
    simp [loopRun, Bool.or_assoc]

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
