/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.CommutingIdempotentLetterCover
public meta import CSLibExt.Computability.Automata.CommutingIdempotentLetterCover

open RetractCover
example : moved (fun _ (a : Bool) => a) true = {false} := by decide
