/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasAlternatingCatalanConvolution

/-! # Sign and normalization of the alternating Lucas–Catalan convolution -/

open MetaMathlibExt

-- With p=2 and n=1, the first two signed summands are 8 and −12. The last contains U₀.
example : (∑ k ∈ Finset.range 3, (-1 : ℤ)^k *
    ((4 : ℕ).choose (2*k) * catalan k * catalan (2-k) : ℤ) *
    lucasU ⟨2, -1, by decide⟩ (2-k) * lucasV ⟨2, -1, by decide⟩ k) = -4 := by
  decide +kernel

-- The even order n=2 gives a positive sum, 2 · 14 · U₄ = 84 for the Fibonacci parameters.
example : (∑ k ∈ Finset.range 5, (-1 : ℤ)^k *
    ((8 : ℕ).choose (2*k) * catalan k * catalan (4-k) : ℤ) *
    lucasU ⟨1, -1, by decide⟩ (4-k) * lucasV ⟨1, -1, by decide⟩ k) = 84 := by
  calc
    _ = _ := lucasU_lucasV_sum_choose_catalan_alternating 1 2
    _ = 84 := by decide +kernel
