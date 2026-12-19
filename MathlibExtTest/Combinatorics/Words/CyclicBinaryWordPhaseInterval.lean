/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.CyclicBinaryWordPhaseInterval
public meta import MathlibExt.Combinatorics.Words.CyclicBinaryWordPhaseInterval

open PhaseWord
private def pairCount (k : Nat) : Int := (k : Int)/2
example : Phase pairCount 2 1 0 := by refine ⟨by decide,by decide,?_⟩; intro i; simp [pairCount]
example : ¬Phase pairCount 2 1 1 := by intro h; have e := h.2.2 1; contradiction
