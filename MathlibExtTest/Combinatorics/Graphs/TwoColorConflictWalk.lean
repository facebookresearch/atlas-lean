/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graphs.TwoColorConflictWalk
public meta import MathlibExt.Combinatorics.Graphs.TwoColorConflictWalk

open ColorConflict SimpleGraph
private theorem e : (⊤ : SimpleGraph Bool).Adj false true := by decide
private def q : (⊤ : SimpleGraph Bool).Walk false true := .cons e .nil
example : (witness (.nil : (⊤ : SimpleGraph Bool).Walk false false) e q).length=2 := rfl
private def p₁ : (⊤ : SimpleGraph (Fin 3)).Walk 0 1 := .cons (by decide) .nil
private def p₂ : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 := .cons (by decide) .nil
example : (witness p₁ (by decide) p₂).length=3 := rfl
