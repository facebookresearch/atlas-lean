/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoSpeedCutUnaryCycleReversals
public meta import CSLibExt.Computability.Automata.TwoSpeedCutUnaryCycleReversals

import Mathlib.Tactic
open CutReversal Finset
private def f : Fin 4 → Fin 4 := ![1,2,0,0]
private def g : Fin 4 → Fin 4 := ![2,0,1,0]
example : ∀ S : Finset (Fin 4),exits f S=exits g S := by decide
example : exits (f ∘ f) {1,3} ≠ exits (g ∘ g) {1,3} := by decide
