/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyGaussian

/-! # Tests for Dalezman's Schatunowsky theorem for the Gaussian integers -/

namespace MathlibExtTest.SchatunowskyGaussian

open MetaMathlibExt

-- The three assertions of the theorem, in order.
example :
    let S : Set GaussianInt :=
      {α | ∀ β : GaussianInt, 1 < β.norm → β.norm < α.norm → IsCoprime α β → Prime β}
    (⟨5, 5⟩ : GaussianInt) ∈ S ∧ (∀ α ∈ S, α.norm ≤ 50) ∧
      ∀ α ∈ S, α.norm = 50 → Associated α ⟨5, 5⟩ :=
  gaussianInt_schatunowsky_max_norm_five_add_five_i

-- In particular no element of norm greater than fifty has the property.
example (α : GaussianInt) (h : 50 < α.norm) :
    ¬ ∀ β : GaussianInt, 1 < β.norm → β.norm < α.norm → IsCoprime α β → Prime β :=
  fun hα => absurd (gaussianInt_schatunowsky_max_norm_five_add_five_i.2.1 α hα) (not_le.2 h)
