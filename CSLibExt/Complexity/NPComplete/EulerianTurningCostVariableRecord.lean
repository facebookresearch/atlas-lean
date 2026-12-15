/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackLookupCopy
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingRecordLookup
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Looking up the ring size and vertex base by its original name

The raw query is looked up in the ordered compact name table. Its generated unary position
selects the same record in the size table. Both tables and the query are read-only; the dense
ordinal is only temporary. The two actual step bounds depend on these table word lengths.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Wire name lookup to query 0, names 1 and ordinal 3. -/
def variableNameIndices : Fin 10 ↪ Fin 13 where
  toFun i := match i.val with
    | 0 => 6
    | 1 => 0
    | 2 => 7
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | 6 => 3
    | 7 => 11
    | 8 => 1
    | _ => 12
  inj' := by decide

/-- Wire metadata lookup to sizes 2, ordinal 3, generated size 4 and base 5. -/
def variableSizeIndices : Fin 9 ↪ Fin 13 where
  toFun i := match i.val with
    | 0 => 6
    | 1 => 4
    | 2 => 7
    | 3 => 5
    | 4 => 8
    | 5 => 3
    | 6 => 9
    | 7 => 10
    | _ => 2
  inj' := by decide

/-- Look up both ring fields and clear the dense ordinal when finished. -/
noncomputable def lookupVariableRecord (l : Fin 13 ↪ K) : Program K Unit :=
  bind (lookupCopiedIndex (variableNameIndices.trans l)) fun _ =>
    bind (lookupRingRecord (variableSizeIndices.trans l)) (fun _ => clear (l 3))

/-- A bound in the two visible framed table sizes, independent of variable names' values. -/
def variableRecordBound (N M : ℕ) : ℕ :=
  (N + 1) * (5 * N + 12) + N * (8 * M + 11) + 5 * N + 4 * M + 13

/-- The actual lookup gives the selected variable's ordered ring metadata, and restores every
register except its two outputs. -/
theorem lookupVariableRecord_run (l : Fin 13 ↪ K) (S : Store K) (keys : List (List Bool))
    (sizes : List ℕ) (q : List Bool) (N M : ℕ) (hq : q ∈ keys)
    (hLen : sizes.length = keys.length) (h₀ : S (l 0) = q) (h₁ : S (l 1) = keys.flatMap delimit)
    (h₂ : S (l 2) = ringCountsWord sizes) (hN : (S (l 1)).length ≤ N) (hM : (S (l 2)).length ≤ M)
    (he : ∀ i : Fin 13, 3 ≤ i.val → S (l i) = []) :
    Works (lookupVariableRecord l) (variableRecordBound N M) S
      (some ((), setTwo S (l 4) (l 5)
        (cnt true (sizes.get ⟨keys.idxOf q, hLen.symm ▸ List.idxOf_lt_length_of_mem hq⟩))
        (cnt true (3 * (sizes.take (keys.idxOf q)).sum)))) := by
  let p := variableNameIndices.trans l
  let r := variableSizeIndices.trans l
  let k := keys.idxOf q
  have hk : k < sizes.length := hLen.symm ▸ List.idxOf_lt_length_of_mem hq
  let m := sizes[k]
  let b := 3 * (sizes.take k).sum
  let T := update S (l 3) (cnt true k)
  let U := setTwo T (l 4) (l 5) (cnt true m) (cnt true b)
  have ne {i j : Fin 13} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hp (i : Fin 10) (h1 : i ≠ 1) (h8 : i ≠ 8) : S (p i) = [] := by
    have h : ∀ i : Fin 10, i ≠ 1 → i ≠ 8 → 3 ≤ (variableNameIndices i).val := by decide
    exact he _ (h i h1 h8)
  have hIndex := lookupCopiedIndex_run p S keys q N h₁ hN h₀ hp
  have tr₈ : T (r 8) = ringCountsWord sizes :=
    (update_of_ne (ne (by decide)) _ _).trans h₂
  have tr₈N : (T (r 8)).length ≤ M := by
    rw [tr₈, ← h₂]
    exact hM
  have tr₅ : T (r 5) = cnt true k := update_self _ _ _
  have tr (i : Fin 9) (h5 : i ≠ 5) (h8 : i ≠ 8) : T (r i) = [] := by
    have h : ∀ i : Fin 9, i ≠ 5 → i ≠ 8 →
        3 ≤ (variableSizeIndices i).val ∧ variableSizeIndices i ≠ 3 := by decide
    obtain ⟨hp, hne⟩ := h i h5 h8
    change update S (l 3) (cnt true k) (l (variableSizeIndices i)) = []
    rw [update_of_ne (ne hne)]
    exact he _ hp
  have hRecord := lookupRingRecord_run r T sizes k M hk tr₈ tr₈N tr₅ tr
  have hu₃ : U (l 3) = cnt true k := by simp [U, T, setTwo]
  have hClear := clear_run (l 3) U
  have huLen : (U (l 3)).length = k := by simp [hu₃, cnt]
  have hOut : update U (l 3) [] = setTwo S (l 4) (l 5) (cnt true m) (cnt true b) := by
    funext x
    by_cases hx₃ : x = l 3
    · subst x; simp [setTwo, he 3 (by decide)]
    by_cases hx₄ : x = l 4
    · subst x; simp [U, setTwo]
    by_cases hx₅ : x = l 5
    · subst x; simp [U, setTwo]
    simp only [U, T, setTwo, update_of_ne hx₃, update_of_ne hx₄, update_of_ne hx₅]
  rw [huLen, hOut] at hClear
  have hTail := bind_some (q := fun _ => clear (l 3)) hRecord hClear
  have h := bind_some (q := fun _ => bind (lookupRingRecord r) (fun _ => clear (l 3))) hIndex hTail
  refine h.mono ?_
  have hidx : k ≤ N := (Nat.le_of_lt (List.idxOf_lt_length_of_mem hq)).trans
    ((frameCount_le keys).trans (h₁ ▸ hN))
  have hmul := Nat.mul_le_mul_right (8 * M + 11) hidx
  unfold variableRecordBound
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
