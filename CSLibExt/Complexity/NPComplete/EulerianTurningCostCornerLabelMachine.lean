/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryScale
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingNumbering

/-!
# Computing a clause slot and interpreting it as a terminal label

The two clause half-edges at rank `r` occupy slots `4*r + shift + side`. Slot order is not
terminal vertex order: the ring first folds the slot index modulo its half-size and then uses
the original slot's parity to select a side. Keep the generated slot separate from the label.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Canonical slot of a clause half-edge at this occurrence rank. -/
def clauseSlotNumber (rank : ℕ) (positive : Bool) (side : Fin 2) : ℕ :=
  4 * rank + (if positive then 0 else 1) + side.val

/-- The slot's exact vertex label, folded into the two halves of the ring's slot order. -/
def terminalLabel (base size slot : ℕ) (evenSlot : Bool) : ℕ :=
  base + size + 2 * (if slot < size then slot else slot - size) + evenSlot.toNat

/-- Compute a clause slot into register 1 using the previously counted occurrence rank. -/
noncomputable def clauseSlotProgram (l : Fin 3 ↪ K) (positive : Bool) (side : Fin 2) :
    Program K Unit :=
  bind (scaleAddUnary (l 0) (l 1) (l 2) 4) fun _ =>
    pushWord (l 1) (cnt true ((if positive then 0 else 1) + side.val))

/-- The verified unary arithmetic for the selected half-edge slot. -/
theorem clauseSlotProgram_run (l : Fin 3 ↪ K) (S : Store K) (r : ℕ) (positive : Bool) (side : Fin 2)
    (h₀ : S (l 0) = cnt true r) (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) :
    Works (clauseSlotProgram l positive side) (8 * r + 10) S
      (some ((), update S (l 1) (cnt true (clauseSlotNumber r positive side)))) := by
  let T := update S (l 1) (cnt true (4 * r))
  let shift := (if positive then 0 else 1) + side.val
  have ne {i j : Fin 3} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have h₁ := scaleAddUnary_run (l 0) (l 1) (l 2) (ne (by decide)) (ne (by decide))
    (ne (by decide)) 4 S r 0 h₀ h₁ h₂
  rw [Nat.add_zero] at h₁
  have hT : T (l 1) = cnt true (4 * r) := update_self _ _ _
  have hp := pushWord_run (l 1) (cnt true shift) T
  rw [hT, show cnt true shift ++ cnt true (4 * r) = cnt true (shift + 4 * r) from
    (List.replicate_add _ _ _).symm] at hp
  have hEq : shift + 4 * r = clauseSlotNumber r positive side := by
    dsimp only [shift, clauseSlotNumber]
    omega
  have hEnd : Works (pushWord (l 1) (cnt true shift)) 1 T
      (some ((), update S (l 1) (cnt true (clauseSlotNumber r positive side)))) := by
    simpa only [T, update_idem, hEq] using hp
  have h := bind_some (q := fun _ => pushWord (l 1) (cnt true shift)) h₁ hEnd
  exact h.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- The terminal number of a canonical slot includes the actual ring fold and parity. -/
theorem terminalVertex_numbering (p : φ.TerminalSlot) :
    (φ.reductionVertices.numbering (.inl (φ.terminalVertex p))).val =
      Machine.terminalLabel (3 * φ.ringJunctionOffset p.1) (φ.ringSize p.1)
        p.2.val (p.2.val % 2 == 0) := by
  let e := junctionRingPort (φ.ringSize p.1) (p.2.cast (φ.ringSize_slots_eq p.1))
  change (φ.reductionVertices.numbering (.inl ⟨p.1, .inr e⟩)).val = _
  rcases he : e with ⟨j, s⟩
  rw [φ.reductionRingTerminal_numbering]
  have hj : j.val = (if p.2.val < φ.ringSize p.1 then p.2.val else p.2.val - φ.ringSize p.1) :=
    (congrArg (fun p => p.1.val) he).symm
  have hs : s = (p.2.val % 2 == 0) := (congrArg Prod.snd he).symm
  rw [hj, hs]
  rfl

/-- The computed occurrence slot denotes the clause port in the graph's exact numbering. -/
theorem cornerPort_numbering (q : φ.Corner) (side : Fin 2) :
    (φ.reductionVertices.numbering (.inl (φ.cornerPort q side))).val =
      let slot := Machine.clauseSlotNumber (φ.occurrenceIndex q).val (φ.literalAt q).2 side
      Machine.terminalLabel (3 * φ.ringJunctionOffset (φ.variableOf q))
        (φ.ringSize (φ.variableOf q)) slot (slot % 2 == 0) :=
  φ.terminalVertex_numbering (φ.cornerSlot q side)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
