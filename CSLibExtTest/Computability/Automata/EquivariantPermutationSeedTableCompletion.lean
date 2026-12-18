/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.EquivariantPermutationSeedTableCompletion
public meta import CSLibExt.Computability.Automata.EquivariantPermutationSeedTableCompletion

import Mathlib.Tactic
open EquivariantSeeds

private def toggle (i : Fin 3) : Fin 3 := ![0,2,1] i
example : ¬∃ e : Fin 3 → Fin 3, e 0 ≠ 0 ∧ ∀ i, e (toggle i) = toggle (e i) := by decide +kernel
