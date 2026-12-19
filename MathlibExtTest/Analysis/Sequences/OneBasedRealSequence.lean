/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.OneBasedRealSequence

/-! # Examples for one-based real sequences -/

open Real.OneBasedSequence

example (x : Real.OneBasedSequence) : equivNat x 0 = x 1 := rfl

example (x : Real.OneBasedSequence) : equivNat x 4 = x 5 := rfl

example (x : ℕ → ℝ) : equivNat.symm x 1 = x 0 := rfl

example (x : ℕ → ℝ) : equivNat.symm x 5 = x 4 := rfl

example (x : Real.OneBasedSequence) : equivNat.symm (equivNat x) = x :=
  equivNat.symm_apply_apply x

example (x : ℕ → ℝ) : equivNat (equivNat.symm x) = x :=
  equivNat.apply_symm_apply x
