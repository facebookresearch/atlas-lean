/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CosinePriorFisher

open InformationTheory Real

-- In the amplitude convention the minimum Dirichlet energy is pi squared divided by four.
example (h g : ℝ → ℝ) (dh : ∀ x, HasDerivAt h (g x) x) (cg : Continuous g)
    (hl : h (-1) = 0) (hr : h 1 = 0) (norm : (∫ x in (-1 : ℝ)..1, h x ^ 2) = 1) :
    π ^ 2 / 4 ≤ ∫ x in (-1 : ℝ)..1, g x ^ 2 := by
  have e := cosine_prior_fisher.1.2 (show 4 * (∫ x in (-1 : ℝ)..1, g x ^ 2) ∈ _ from
    ⟨h, g, ⟨dh, cg, hl, hr, norm⟩, rfl⟩)
  linarith
