/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ThreeLetterProjectionAmalgamation
public meta import MathlibExt.Combinatorics.Words.ThreeLetterProjectionAmalgamation

open PairAmalgam
example : Realizes id (fun (i j : Fin 3) => i<j) {0,1,2} (fun i => i.val) :=
  ⟨fun _ _ _ _ h => Fin.ext h,fun _ _ _ _ => Iff.rfl⟩
