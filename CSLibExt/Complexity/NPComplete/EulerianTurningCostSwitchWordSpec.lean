/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchBlockEmit
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchCounts

/-!
# Relating the generated switch word to the fixed mathematical schedule

Every retained ordered pair is written in the original traversal order. Repeating the complete
block once per wire gives the fixed universal switch schedule. The word stores the exact
one-based count fields expected by the later gap traversal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program

/-- Flatten the unary pair records of another ordered switch list. -/
def switchRecordsWord {n : ℕ} (ss : List (Fin n × Fin n)) : List Bool :=
  ss.flatMap fun p => switchPairWord p.1.val p.2.val

/-- The precise word needed for the fixed switch network. -/
def switchScheduleWord (n : ℕ) : List Bool := switchRecordsWord (switchSchedule n)

private theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_range]
  · intro i ha hb
    simp

/-- The generated block word is the original switch block with exact order and fields. -/
theorem switchBlockWord_eq (n : ℕ) : switchBlockWord n = switchRecordsWord (switchBlock n) := by
  have hrow (i : Fin n) (xs : List (Fin n)) :
      xs.flatMap (fun j => switchFragment i.val j.val) =
        (xs.filter fun j => decide (i ≠ j)).flatMap (fun j => switchPairWord i.val j.val) := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      by_cases h : i = j
      · subst j
        have hf : switchFragment i.val i.val = [] := by simp [switchFragment]
        have he : decide (i ≠ i) = false := by simp
        simp only [List.flatMap_cons, hf, List.nil_append, List.filter_cons, he,
          Bool.false_eq_true, ite_false, ih]
      · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
        have hf : switchFragment i.val j.val = switchPairWord i.val j.val := by
          simp [switchFragment, hv]
        have he : decide (i ≠ j) = true := decide_eq_true h
        simp only [List.flatMap_cons, hf, List.filter_cons, he, ite_true, ih]
  unfold switchBlockWord switchRecordsWord switchBlock
  rw [← finRange_val n, List.flatMap_map, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  unfold switchRowWord
  rw [← finRange_val n, List.flatMap_map, List.flatMap_map]
  exact hrow i (List.finRange n)

/-- The complete schedule is the repeated forward word of the exact block. -/
theorem switchScheduleWord_eq (n : ℕ) : switchScheduleWord n =
    (List.replicate n (switchBlockWord n)).flatten := by
  have h (r : ℕ) : switchRecordsWord (List.replicate r (switchBlock n)).flatten =
      (List.replicate r (switchRecordsWord (switchBlock n))).flatten := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have hAppend (ss tt : List (Fin n × Fin n)) :
          switchRecordsWord (ss ++ tt) = switchRecordsWord ss ++ switchRecordsWord tt :=
        List.flatMap_append
      simp only [List.replicate_succ, List.flatten_cons, hAppend, ih]
  unfold switchScheduleWord switchSchedule
  rw [switchBlockWord_eq]
  exact h n

/-- Bound the actual two-frame block representation in the generated wire count. -/
theorem switchBlockWord_length_le (n : ℕ) :
    (switchBlockWord n).length ≤ n * (n - 1) * (4 * n + 2) := by
  have h (xs : List (Fin n × Fin n)) : (switchRecordsWord xs).length ≤ xs.length * (4 * n + 2) := by
    induction xs with
    | nil => simp [switchRecordsWord]
    | cons p ps ih =>
      have h₁ := p.1.isLt
      have h₂ := p.2.isLt
      simp only [switchRecordsWord, List.flatMap_cons, List.length_append, switchPairWord,
        length_delimit, cnt, List.length_replicate, List.length_cons,
        Nat.succ_mul ps.length (4 * n + 2)] at ih ⊢
      omega
  rw [switchBlockWord_eq, ← switchBlock_length]
  exact h (switchBlock n)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
