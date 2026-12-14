/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.NormDominationCauchy

/-!
# Tests for Cauchy sequences under norm domination

A seminorm is dominated by itself with the constants `1` and `2`.
-/

namespace MathlibExtTest.Analysis.Normed.NormDominationCauchy

open MetaMathlibExt

example {X : Type*} [AddCommGroup X] [Module ℝ X] (P : Seminorm ℝ X) (u : ℕ → X)
    (hu : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, P (u m - u n) < ε) :
    ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, P (u m - u n) < ε :=
  cauchy_of_seminorm_le_const_mul P P one_pos (fun v => by rw [one_mul]) u hu

example {X : Type*} [AddCommGroup X] [Module ℝ X] (P : Seminorm ℝ X) (u : ℕ → X)
    (hu : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, P (u m - u n) < ε) :
    ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, P (u m - u n) < ε :=
  cauchy_of_seminorm_le_const_mul P P two_pos
    (fun v => le_mul_of_one_le_left (apply_nonneg P v) one_le_two) u hu

end MathlibExtTest.Analysis.Normed.NormDominationCauchy
