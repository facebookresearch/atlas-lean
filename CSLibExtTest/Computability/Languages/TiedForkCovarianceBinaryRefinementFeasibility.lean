/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TiedForkCovarianceBinaryRefinementFeasibility
public meta import CSLibExt.Computability.Languages.TiedForkCovarianceBinaryRefinementFeasibility

import Mathlib.Tactic
open TiedForks TiedForks.Tree

example : fringe (comb (tip (2 : ℕ)) [1,1]) = [2,1,1] := by decide

private def wt (i : Fin 3) := if i = 0 then 2 else 1
private def a := tip (0 : Fin 3)
private def b := tip (1 : Fin 3)
private def c := tip (2 : Fin 3)

example : physical wt 1 (fork (fork a b) c) ∧ ¬physical wt 1 (fork a (fork b c)) := by
  have pos : ∀ i, 0 < wt i := by decide
  rw [forkCaps _ pos _ (by norm_num),forkCaps _ pos _ (by norm_num)]
  constructor
  · intro x y h; simp [nodes,a,b,c] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [fringe,wt]
  · intro h; have e:=h b c (by simp [nodes]); norm_num [fringe,b,c,wt] at e
