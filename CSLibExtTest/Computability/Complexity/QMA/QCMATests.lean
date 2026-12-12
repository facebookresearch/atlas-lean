/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.QCMA
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.TuringMachine.Program

/-!
# Tests: QCMA for promise problems
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QMA.QCMA

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory

-- The constant-output machine of `DefinitionsTests.lean`, which outputs the empty gate list.
private def nilGatesMachine : Turing.FinTM2 where
  K := Unit
  Γ _ := Bool
  k₀ := ()
  k₁ := ()
  Λ := Unit
  σ := Bool
  main := ()
  initialState := false
  m _ := .pop () (fun _ a => a.isSome) <|
    .branch id (.goto fun _ => ()) .halt

private theorem nilGatesMachine_run (bs : List Bool) (v : Bool) :
    MetaMathlibExt.TM2Program.Run nilGatesMachine.m (bs.length + 1)
      ⟨some (), v, fun _ => bs⟩ ⟨none, false, fun _ => []⟩ := by
  induction bs generalizing v with
  | nil => exact MetaMathlibExt.TM2Program.Run.single rfl
  | cons a bs ih =>
    exact (ih true).head (c := ⟨some (), v, fun _ => a :: bs⟩) rfl

private theorem isPolyTime_nilGates : IsPolyTime (fun _ : List Bool => ([] : List QGate)) := by
  refine ⟨{
    tm := nilGatesMachine
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun input => ⟨⟨(MetaMathlibExt.BitstringEncoding.bitEncode input).length + 1,
      ?_⟩, ?_⟩ }⟩
  · change MetaMathlibExt.TM2Program.Run nilGatesMachine.m _
      (Turing.initList nilGatesMachine
        ((MetaMathlibExt.BitstringEncoding.bitEncode input).map id))
      (Turing.haltList nilGatesMachine
        ((MetaMathlibExt.BitstringEncoding.bitEncode ([] : List QGate)).map id))
    erw [List.map_id, List.map_id]
    exact nilGatesMachine_run (MetaMathlibExt.BitstringEncoding.bitEncode input) false
  · change (MetaMathlibExt.BitstringEncoding.bitEncode input).length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval
        (MetaMathlibExt.BitstringEncoding.bitEncode input).length
    simp

/-- The empty promise problem is in QCMA, with the empty verifier and no witness or ancilla
qubits. -/
theorem qcmaPromise_empty : QCMAPromise ∅ ∅ :=
  ⟨0, 0, 0, fun _ => [], isPolyTime_nilGates, fun x => by simp, fun x g hg => by simp at hg,
    fun x hx => by simp at hx, fun x hx => by simp at hx⟩

#print axioms qcmaPromise_empty

end CslibTest.Complexity.Classes.QMA.QCMA
