/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers

example : ¬ IsPrimitiveWeird 0 := by unfold IsPrimitiveWeird; decide
example : ¬ IsPrimitiveWeird 1 := by unfold IsPrimitiveWeird; decide
example : IsPrimitiveWeird 70 := by unfold IsPrimitiveWeird; decide +kernel
example : ¬ IsPrimitiveWeird 140 := by unfold IsPrimitiveWeird; decide +kernel

example (h : infinitely_many_primitive_weird_numbers) :
    Set.Infinite {n : ℕ | n.Weird} := by
  change Set.Infinite {n : ℕ | IsPrimitiveWeird n} at h
  exact h.mono (show {n : ℕ | IsPrimitiveWeird n} ⊆ {n : ℕ | n.Weird} from
    fun n hn => by
      have primitive_definition : n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird := hn
      exact primitive_definition.1)
