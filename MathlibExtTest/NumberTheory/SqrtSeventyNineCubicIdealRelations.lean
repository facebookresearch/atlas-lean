/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtSeventyNineCubicIdealRelations

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (ht : θ ^ 2 = 79) : ∃ t : 𝓞 K, (span ({3, 1 + t} : Set (𝓞 K))) ^ 3 =
      span {17 + 2 * t} := by
  obtain ⟨t, _, _, _, _, h, _⟩ := sqrt_seventy_nine_cubic_ideal_relations hK θ ht
  exact ⟨t, h⟩
