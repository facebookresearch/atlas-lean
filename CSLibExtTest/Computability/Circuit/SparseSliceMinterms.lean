/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.SparseSliceMinterms
public meta import CSLibExt.Computability.Circuit.SparseSliceMinterms

open SparseSlice
private def a : Fin 2 → Bool := fun i => i == 0
private def b : Fin 2 → Bool := fun i => i == 1
#guard interpret a (compile [a,b]) == (true,13)
#guard interpret (fun _ => false) (compile [a,b]) == (false,13)
#guard interpret b (compile []) == (false,1)
#guard interpret (fun _ : Fin 0 => false) (compile [fun _ => true]) == (true,3)
