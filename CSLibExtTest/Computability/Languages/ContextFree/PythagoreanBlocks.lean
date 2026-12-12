/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.PythagoreanBlocks

/-! # Block order, zero lengths, and nontrivial triples -/

open Cslib.Language

private def runs (a b c : ℕ) : List (Fin 3) :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

private instance decidableTestMem (w : List (Fin 3)) : Decidable (w ∈ pythagoreanBlocks) := by
  unfold pythagoreanBlocks
  change Decidable (_ ∧ _)
  infer_instance

example : [] ∈ pythagoreanBlocks := by decide
example : runs 0 7 7 ∈ pythagoreanBlocks := by decide
example : runs 7 0 7 ∈ pythagoreanBlocks := by decide
example : runs 5 12 13 ∈ pythagoreanBlocks := by decide
example : runs 8 6 10 ∈ pythagoreanBlocks := by decide
example : runs 5 12 12 ∉ pythagoreanBlocks := by decide
-- The counts form a triple, but the first two letters appear in the wrong order.
example : (2 :: [0]) ∉ pythagoreanBlocks := by decide

#print axioms pythagoreanBlocks_not_isContextFree
#print axioms pythagoreanBlocks_not_isRegular
