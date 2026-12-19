/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.Arithmetic.MultiplicationCircuits
public meta import CSLibExt.Computability.Circuit.Arithmetic.MultiplicationCircuits

/-! # Tests for the quadratic-size NAND multiplier -/

namespace Cslib.Circuits

example : (nandMultiplier 0).size = 0 := Nat.le_zero.mp (by simpa using (nandMultiplier_spec 0).1)

example : List.ofFn (mulInput 2#2 1#2) = [false, true, true, false] := by decide

-- Supply raw circuit inputs independently of `mulInput`. In particular the two-bit case
-- checks both high output bits, including the carry in 3 * 3 = 9.
#eval show IO Unit from do
  for n in [0, 1, 2] do
    let C := nandMultiplier n
    unless C.size ≤ 48 * n ^ 2 do
      throw (IO.userError s!"size bound failed at width {n}")
    for packed in List.range (2 ^ (2 * n)) do
      let x := packed % 2 ^ n
      let y := packed / 2 ^ n
      let input := fun (j : Fin (2 * n)) => packed.testBit j.val
      -- Evaluate in topological order, caching each gate so fan-out does not duplicate work.
      let values := C.program.foldl (fun (v : Array Bool) line =>
        v.push (line.eval (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1)) input fun j => v[j.val]!)) #[]
      let output := Wire.elim input (fun (j : Fin C.size) => values[j.val]!) ∘ C.outputs
      for i in List.finRange (2 * n) do
        unless output i == (x * y).testBit i.val do
          throw (IO.userError s!"wrong bit {i.val} for {x} * {y} at width {n}")

#print axioms nandMultiplier_spec
#print axioms exists_nandMultiplier_quadratic

end Cslib.Circuits
