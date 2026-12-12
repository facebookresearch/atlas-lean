/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.ReturnAddressTape
public meta import CSLibExt.Computability.Machines.ReturnAddressTape

open ReturnTape
private def prog : Nat → Option (Instr Nat)
  | 0 => some (.call 1 3) | 1 => some (.call 2 4) | 2 => some .ret | 4 => some .ret | _ => none
#guard source prog (2,[]) == none
#guard tick prog (some 2,[4,3],[]) == some (none,[3],[4])
#guard tick prog (none,[3],[4]) == some (some 4,[3],[])
#guard (List.range 6).foldlM (fun x _ => tick prog x) (some 0,[],[]) == some (some 3,[],[])
