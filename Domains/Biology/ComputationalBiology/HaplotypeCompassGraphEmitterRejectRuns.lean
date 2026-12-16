/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterStreamRuns

/-! # Physical rejection of incomplete graph words

The machine rejects missing unary delimiters and incomplete endpoint pairs before any output
conversion phase. These runs retain the private row accumulator and leave the output empty.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity.Karp

-- A nonempty cut-off first endpoint does not count as an end-of-stream boundary.
theorem run_incomplete_first (n budget u : ℕ) (hu : 0 < u) (z : List Bool) (flag : Bool) :
    Run prog (u + 1)
      ⟨some (.edgeRead true), flag, edgeState n budget 0 0 (cnt true u) z⟩
      ⟨some .done, true, edgeState n budget u 0 [] z⟩ := by
  have r0 := run_edgeRead_prefix n budget 0 0 u [] z true flag
  have hne : u ≠ 0 := by omega
  simp only [Nat.zero_add, List.append_nil, hne, ite_false] at r0
  have r1 := run_edgeRead_empty false true (edgeState n budget u 0 [] z) rfl
  exact r0.trans r1

-- A second endpoint must have its own delimiter, even when its unary value is zero.
theorem run_incomplete_second (n budget u v : ℕ) (z : List Bool) (flag : Bool) :
    Run prog (v + 1)
      ⟨some .secondRead, flag, edgeState n budget u 0 (cnt true v) z⟩
      ⟨some .done, true, edgeState n budget u v [] z⟩ := by
  have r0 := run_secondRead_prefix n budget u 0 v [] z flag
  simp only [Nat.zero_add, List.append_nil] at r0
  have r1 := run_secondRead_empty (if v = 0 then flag else true)
    (edgeState n budget u v [] z) rfl
  exact r0.trans r1

-- The first endpoint bound is checked before loop detection and rejects equality with n.
theorem run_invalid_first_bound (n budget u v : ℕ) (hu : n ≤ u)
    (xs z : List Bool) (flag : Bool) :
    RunLe prog (3 * n + 4)
      ⟨some (.compare .firstBound), flag, edgeState n budget u v xs z⟩
      ⟨some .done, false, edgeState n budget u v xs z⟩ := by
  have hr := run_compare .firstBound u n flag (edgeState n budget u v xs z) rfl rfl rfl rfl
  have hl : afterComparison .firstBound (compare u n) = .done := by
    cases hc : compare u n with
    | lt => exact False.elim (by have h := Nat.compare_eq_lt.1 hc; omega)
    | eq => rfl
    | gt => rfl
  rw [hl] at hr
  have hm := Nat.min_le_right u n
  exact hr.le (by split_ifs <;> omega)

-- An invalid second endpoint rejects after the first endpoint has already passed its bound.
theorem run_invalid_second_bound (n budget u v : ℕ) (hv : n ≤ v)
    (xs z : List Bool) (flag : Bool) :
    RunLe prog (3 * n + 4)
      ⟨some (.compare .secondBound), flag, edgeState n budget u v xs z⟩
      ⟨some .done, false, edgeState n budget u v xs z⟩ := by
  have hr := run_compare .secondBound v n flag (edgeState n budget u v xs z) rfl rfl rfl rfl
  have hl : afterComparison .secondBound (compare v n) = .done := by
    cases hc : compare v n with
    | lt => exact False.elim (by have h := Nat.compare_eq_lt.1 hc; omega)
    | eq => rfl
    | gt => rfl
  rw [hl] at hr
  have hm := Nat.min_le_right v n
  exact hr.le (by split_ifs <;> omega)

private theorem edgeState_input_reject (n budget u v : ℕ) (xs ys z : List Bool) :
    update (edgeState n budget u v ys z) .X (inputBits xs) =
      edgeState n budget u v xs z := by
  funext k
  cases k <;> simp [edgeState]

-- A dangling or cut-off second endpoint rejects the entire physical pair word.
theorem run_incomplete_pair (n budget u v : ℕ) (z : List Bool) (flag : Bool) :
    Run prog (u + v + 2)
      ⟨some (.edgeRead true), flag,
        edgeState n budget 0 0 (cnt true u ++ false :: cnt true v) z⟩
      ⟨some .done, true, edgeState n budget u v [] z⟩ := by
  have r0 := run_edgeRead_prefix n budget 0 0 u (false :: cnt true v) z true flag
  simp only [Nat.zero_add] at r0
  have r1 := run_edgeRead_false (if u = 0 then true else false)
    (if u = 0 then flag else true) (cnt true v)
    (edgeState n budget u 0 (false :: cnt true v) z) rfl
  rw [edgeState_input_reject] at r1
  have r2 := run_incomplete_second n budget u v z false
  have rr := (r0.trans r1).trans r2
  convert rr using 1; omega

-- A word with no unary delimiter consists entirely of true bits.
private theorem readUnaryLength_none_word (x : List Bool)
    (hx : Cslib.CookLevin.readUnaryLength x = none) : x = cnt true x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [Cslib.CookLevin.readUnaryLength] at hx
    | true =>
      have ht : Cslib.CookLevin.readUnaryLength xs = none := by
        cases he : Cslib.CookLevin.readUnaryLength xs with
        | none => rfl
        | some p => simp [Cslib.CookLevin.readUnaryLength, he] at hx
      have hword := ih ht
      simpa only [List.length_cons, cnt_succ] using congrArg (true :: ·) hword

-- An arbitrary nonempty first-endpoint word with no delimiter physically rejects.
theorem run_first_parse_none (n budget : ℕ) (x z : List Bool) (hx : x ≠ [])
    (hr : Cslib.CookLevin.readUnaryLength x = none) (flag : Bool) :
    Run prog (x.length + 1) ⟨some (.edgeRead true), flag, edgeState n budget 0 0 x z⟩
      ⟨some .done, true, edgeState n budget x.length 0 [] z⟩ := by
  have he := readUnaryLength_none_word x hr
  have hp : 0 < x.length := List.length_pos_iff.mpr hx
  have rr := run_incomplete_first n budget x.length hp z flag
  rwa [← he] at rr

-- An arbitrary second-endpoint word with no delimiter physically rejects.
theorem run_second_parse_none (n budget u : ℕ) (x z : List Bool)
    (hr : Cslib.CookLevin.readUnaryLength x = none) (flag : Bool) :
    Run prog (x.length + 1) ⟨some .secondRead, flag, edgeState n budget u 0 x z⟩
      ⟨some .done, true, edgeState n budget u x.length [] z⟩ := by
  have he := readUnaryLength_none_word x hr
  have rr := run_incomplete_second n budget u x.length z flag
  rwa [← he] at rr

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
