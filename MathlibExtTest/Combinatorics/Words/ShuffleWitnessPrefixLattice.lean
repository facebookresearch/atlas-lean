/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ShuffleWitnessPrefixLattice
public meta import MathlibExt.Combinatorics.Words.ShuffleWitnessPrefixLattice

open WeaveOrder
example : Fits (fun _ => true) (fun _ => true) (fun _ => true) 2 1 (fun i => min i 1) := by
  refine ⟨rfl,rfl,?_⟩; intro t h; have split : t=0 ∨ t=1 := by omega
  rcases split with rfl|rfl <;> decide
