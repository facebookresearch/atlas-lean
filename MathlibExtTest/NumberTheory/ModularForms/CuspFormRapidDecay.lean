/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.CuspFormRapidDecay

/-! Tests for `MathlibExt.NumberTheory.ModularForms.CuspFormRapidDecay`. -/

open Complex CongruenceSubgroup MetaMathlibExt.OesterleFundamentalIdentity

namespace MathlibExtTest.CuspFormRapidDecay

variable (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)

example : RapidDecayInStrips (CuspForm.completedLFunction N f) Set.univ :=
  CuspForm.rapidDecayInStrips_completedLFunction N f

-- Unfolded: for every `k` and strip `σ₁ ≤ Re s ≤ σ₂`, `|t|^k |Λ(f, σ + it)|` is bounded for
-- large `|t|`.
example (k : ℕ) (σ₁ σ₂ : ℝ) : ∃ C T : ℝ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T ≤ |t| →
    ‖CuspForm.completedLFunction N f (σ + t * I)‖ * |t| ^ k ≤ C :=
  CuspForm.rapidDecayInStrips_completedLFunction N f k σ₁ σ₂ (Set.subset_univ _)

end MathlibExtTest.CuspFormRapidDecay
