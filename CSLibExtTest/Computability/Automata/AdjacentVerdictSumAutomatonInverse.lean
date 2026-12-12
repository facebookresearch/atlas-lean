/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.AdjacentVerdictSumAutomatonInverse
public meta import CSLibExt.Computability.Automata.AdjacentVerdictSumAutomatonInverse

open EdgeVerdict
#guard reading (fun b (_ : Unit) => !b) id true () == 1
#guard reading (fun b (_ : Unit) => b) id true () == 2
