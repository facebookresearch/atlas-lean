/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ThreeAddressSpanTapeReconstruction
public meta import CSLibExt.Computability.Machines.ThreeAddressSpanTapeReconstruction

open TripleSeek
#guard span (fun i : Nat => (i:ℤ)*2-7) 0 5 3 == 10

example : let u := fun i : Fin 4 => (i.val : ℤ)
    let v := fun i : Fin 4 => if i=0 then (3:ℤ) else if i=3 then 0 else i.val
    (∀ a b c,a≠b → b≠c → a≠c → span u a b c=span v a b c) ∧ u 1-u 0≠v 1-v 0 := by decide
