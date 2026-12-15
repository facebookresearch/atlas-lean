/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeSlotMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCapLabels

/-!
# A pair of consecutive cyclic slots in the spoke pass

A single loop iteration visits the even slot `2*i` and then the odd slot `2*i+1`.
The original parity is known in finite control without scanning the count for parity.
The wire index changes only on the available slots and may advance zero, one or two times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Generate the even slot using the loop's completed count, and a constant zero offset. -/
def spokePairSlotIndices : Fin 11 ↪ Fin 19 where
  toFun i := match i.val with
    | 0 => 16
    | 1 => 17
    | 2 => 18
    | 3 => 0
    | 4 => 8
    | 5 => 9
    | _ => ⟨i.val + 4, by have := i.isLt; omega⟩
  inj' := by decide

/-- A single spoke-candidate layout while visiting two slots in one bounded iteration. -/
def spokePairPortLayout (l : Fin 19 ↪ K) : Fin 16 ↪ K :=
  (Fin.castLEEmb (by decide : 16 ≤ 19)).trans l

/-- Go to the odd slot, print its possible spoke, and discard the slot number. -/
noncomputable def emitOddSpoke (l : Fin 19 ↪ K) : Program K Unit :=
  bind (pushWord (l 0) [true]) fun _ =>
    bind (emitSpokeSlot (spokePairPortLayout l) false) (fun _ => clear (l 0))

/-- Visit the even and odd slots of a pair in increasing order. -/
noncomputable def emitSpokePair (l : Fin 19 ↪ K) : Program K Unit :=
  bind (capLeftLabel (spokePairSlotIndices.trans l)) fun _ =>
    bind (emitSpokeSlot (spokePairPortLayout l) true) (fun _ => emitOddSpoke l)

/-- The mathematical labels of the two successive slots. -/
def spokePairLabels (base m i : ℕ) : ℕ × ℕ :=
  (terminalLabel base m (2 * i) true, terminalLabel base m (2 * i + 1) false)

/-- The list of available labels at this pair retains even then odd order. -/
def spokePairFree (rows : List (List Bool)) (base m i : ℕ) : List ℕ :=
  let p := spokePairLabels base m i
  [p.1, p.2].filter (fun v => decide (cnt true v ∉ rows))

/-- The ordered spoke from each label uses the next available wire index. -/
def spokeRowsFrom (b : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | j, v :: vs => (v, b + j) :: spokeRowsFrom b (j + 1) vs

/-- The direct arithmetic decision advances by at most one at a slot. -/
theorem spokeSlotNext_le (rows : List (List Bool)) (j v : ℕ) : spokeSlotNext rows j v ≤ j + 1 := by
  unfold spokeSlotNext
  split <;> omega

/-- Two successive decisions select the same rows as the ordered free-label filter. -/
theorem spokePairFragments_eq (rows : List (List Bool)) (base m i total j : ℕ) :
    let p := spokePairLabels base m i
    let k := spokeSlotNext rows j p.1
    spokeSlotFragment rows total j p.1 ++ spokeSlotFragment rows total k p.2 =
      bitEncode (spokeRowsFrom total j (spokePairFree rows base m i)) ∧
      spokeSlotNext rows k p.2 = j + (spokePairFree rows base m i).length := by
  dsimp only
  have hEnc (xs : List (ℕ × ℕ)) : bitEncode xs = xs.flatMap (fun p => delimit (bitEncode p)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change delimit (bitEncode x) ++ bitEncode xs =
        delimit (bitEncode x) ++ xs.flatMap (fun p => delimit (bitEncode p))
      rw [ih]
  by_cases h₀ : cnt true (spokePairLabels base m i).1 ∈ rows <;>
    by_cases h₁ : cnt true (spokePairLabels base m i).2 ∈ rows <;>
    simp [spokeSlotFragment, spokeSlotNext, spokePairFree, spokeRowsFrom, h₀, h₁, hEnc]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
