/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandProc
meta import CSLibExt.Computability.Circuit.NandProc

/-! Executable checks for scoped declarations, nested calls and sharing of actual arguments. -/

namespace Cslib.Circuits.NandProc

private def pair {α : Type} (a b : α) (i : Fin 2) := if i = 0 then a else b
private def triple {α : Type} (a b c : α) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

-- The first declaration has three formal inputs and a local intermediate gate.
private def firstBody : Circuit (signature []) 3 1 :=
  let p : Program (signature []) 3 1 := .gate .empty ⟨(), pair (.input 1) (.input 2)⟩
  ⟨p.gate ⟨(), pair (.gate 0) (.input 0)⟩, fun _ => .gate 1⟩

-- The second calls the first, aliasing two arguments. It reads the return wire twice.
private def nextBody : Circuit (signature [3]) 2 1 :=
  let p : Program (signature [3]) 2 1 :=
    .gate .empty ⟨none, triple (.input 0) (.input 1) (.input 1)⟩
  ⟨p.gate ⟨some (), pair (.gate 0) (.gate 0)⟩, fun _ => .gate 1⟩

private def declarations := (Library.empty.declare firstBody).declare nextBody

-- Refer to both definitions; different calls have local gate zero but must not capture one another.
private def calls : Circuit (signature [2, 3]) 3 5 :=
  let a : Program (signature [2, 3]) 3 1 :=
    .gate .empty ⟨some none, triple (.input 1) (.input 2) (.input 0)⟩
  let b := a.gate ⟨none, pair (.gate 0) (.input 0)⟩
  let c := b.gate ⟨none, pair (.input 2) (.gate 0)⟩
  ⟨c, fun j => if j = 0 then .gate 2 else if j = 1 then .gate 1 else
    if j = 2 then .gate 0 else if j = 3 then .gate 2 else .input 1⟩

-- No target-side procedure symbols, even definitionally. Cost is 2 + 3 + 3, not a tree cost.
private def flat : Circuit (Signature.mk Unit (fun _ => 2)) 3 5 := declarations.compile calls

#guard flat.size == 8
#guard calls.program.cost declarations.gateCost == 8

-- All eight assignments, including output order, repeated outputs and a directly selected input.
#guard [false, true].all fun x => [false, true].all fun y => [false, true].all fun z => Id.run do
  let a := (!y) || (z && x)
  let b := a && !x
  let c := z && !a
  let expected := [c, b, a, c, y]
  let input := triple x y z
  return List.ofFn (calls.eval declarations.meaning input) == expected &&
    List.ofFn (flat.eval Library.empty.meaning input) == expected

-- A two-argument procedure returning just its second formal must add no gates at a call site.
private def projection : Library [2] := .declare .empty (.wiring (signature []) (fun _ => 1))
private def projectionCall : Circuit (signature [2]) 2 1 :=
  ⟨.gate .empty ⟨none, pair (.input 1) (.input 0)⟩, fun _ => .gate 0⟩

#guard (projection.compile projectionCall).size == 0
#guard List.ofFn ((projection.compile projectionCall).eval Library.empty.meaning (pair true false))
  == [true]

end Cslib.Circuits.NandProc
