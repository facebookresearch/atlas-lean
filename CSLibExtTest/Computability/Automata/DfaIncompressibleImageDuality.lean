/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaIncompressibleImageDuality
public meta import CSLibExt.Computability.Automata.DfaIncompressibleImageDuality

open RankImage
private def overwrite : DFA Bool Bool := ⟨fun _ b => b,false,∅⟩
#guard (image overwrite Finset.univ []).card == 2
#guard (image overwrite Finset.univ [true,false]).card == 1
example : Apart overwrite {true} := by intro w x hx y hy _; simp_all
