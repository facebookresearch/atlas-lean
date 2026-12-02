/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem479.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem479

example : Int.ModEq (2 : ℤ) ((2 : ℤ) ^ 2) 0 := by decide
example : Int.ModEq (3 : ℤ) ((2 : ℤ) ^ 3) (-1) := by decide
example : ¬ Int.ModEq (3 : ℤ) ((2 : ℤ) ^ 3) 1 := by decide
example : Int.ModEq (0 : ℤ) ((2 : ℤ) ^ 0) 1 := by decide
example (h : infinitely_many_self_modulus_power_residues) :
    Set.Infinite {n : ℕ | Int.ModEq (n : ℤ) ((2 : ℤ) ^ n) (-1)} := h (-1) (by decide)
example (h : infinitely_many_self_modulus_power_residues) :
    Set.Infinite {n : ℕ | Int.ModEq (n : ℤ) ((2 : ℤ) ^ n) 0} := h 0 (by decide)
