/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Decidability of Presburger arithmetic
-/
module

public import Mathlib.ModelTheory.Basic

/-! # The first-order language of Presburger arithmetic -/

@[expose] public section

namespace Cslib.Logic.PresburgerWanted

/-- Function symbols of Presburger arithmetic: `0`, `S`, `+`. -/
inductive PresburgerFunctions : ℕ → Type
  /-- The constant `0`. -/
  | zero : PresburgerFunctions 0
  /-- The successor function `S`. -/
  | succ : PresburgerFunctions 1
  /-- Addition. -/
  | add : PresburgerFunctions 2

/-- Relation symbols of Presburger arithmetic: `<` only. -/
inductive PresburgerRelations : ℕ → Type
  /-- Less-than, binary. -/
  | lt : PresburgerRelations 2

/-- The first-order language of Presburger arithmetic: function symbols `0`, `S`, `+` and
the relation `<`. Multiplication is deliberately absent. -/
def PresburgerLanguage : FirstOrder.Language where
  Functions := PresburgerFunctions
  Relations := PresburgerRelations

end Cslib.Logic.PresburgerWanted
