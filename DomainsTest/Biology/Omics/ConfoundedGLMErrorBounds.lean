/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMErrorBounds

/-!
# Tests for the estimation error of the joint maximum likelihood estimate

Theorem 2 instantiated for the two families of the source's simulations that have the whole line
as natural parameter domain: the unit-variance Gaussian family and the Poisson family, with
`C = 2`, `ν = 2` and `δ = 2`.
-/

@[expose] public section

open MathlibExt.Probability WantedExt.Biology.Omics.ConfoundedGLMErrorBoundsWanted

namespace DomainsTest.Biology.Omics.ConfoundedGLMErrorBounds

/-- Theorem 2 for the unit-variance Gaussian family. -/
example := jointMLE_estimation_error (gaussianFamily 1 one_ne_zero) (C := 2) (ν := 2) (δ := 2)
  (by norm_num) (by norm_num) (by norm_num)

/-- Theorem 2 for the Poisson family. -/
example := jointMLE_estimation_error poissonFamily (C := 2) (ν := 2) (δ := 2)
  (by norm_num) (by norm_num) (by norm_num)

end DomainsTest.Biology.Omics.ConfoundedGLMErrorBounds
