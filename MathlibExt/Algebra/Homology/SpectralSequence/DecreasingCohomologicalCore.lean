/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.PageCore

/-!
# Compatibility for the native decreasing cohomological page recipe

The existing skeletal page recipe has the same integer cuts, total degree,
and differential bidegree. This compatibility name retains that actual
recipe and its inherited first-page and spectral-sequence computations.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Abelian.SpectralObject

/-- The existing native skeletal recipe, under the retained decreasing-filtration name. -/
@[simps!]
abbrev coreE₁DecreasingCohomological := skeletalPageCore

end CategoryTheory.Abelian.SpectralObject
