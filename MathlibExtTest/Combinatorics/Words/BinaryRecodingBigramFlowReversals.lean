/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryRecodingBigramFlowReversals
public meta import MathlibExt.Combinatorics.Words.BinaryRecodingBigramFlowReversals

import Mathlib.Tactic
open CutBigram
example : (arcs (0:Nat) [1,2,0]).count (0,1)=1 ∧ (arcs (0:Nat) [2,1,0]).count (0,1)=0 := by decide
private def a : List (Fin 3) := [1,2,0,1,2,0]
private def b : List (Fin 3) := [2,1,0,2,1,0]
example : ∃ u : List (Fin 3), (0::u).getLast (by simp)=0 ∧ (arcs 0 u).count (0,1)=1 := by
  obtain ⟨u,last,mid,_,_⟩:=interpolate 0 b a 0 1 (by decide) (by decide) 1 (by decide) (by decide)
  exact ⟨u,last,mid⟩
