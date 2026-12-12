/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedImmunityCeiling

open BooleanCube Finset
open scoped BigOperators

-- With three variables a biased nonconstant function cannot have immunity of order two.
example (f : BoolCube 3 → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (nc : ∃ x y, f x ≠ f y)
    (bias : (𝔼 x, f x) ≠ 0) :
    ¬ ∀ S : Finset (Fin 3), S.Nonempty → S.card ≤ 2 → boolFourierCoeff 3 f S = 0 := by
  intro h; exact (by decide : ¬3*(2+1) ≤ 2*3) (biased_correlation_immunity_ceiling f hf nc bias h)
