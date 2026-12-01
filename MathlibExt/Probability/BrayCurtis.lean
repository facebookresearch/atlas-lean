/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! # Bray–Curtis dissimilarity -/

@[expose] public section

namespace MathlibExt.Probability

/-- The Bray–Curtis dissimilarity of two nonnegative real vectors on the same finite type is
 the sum of absolute coordinate differences divided by the sum of all coordinates of both vectors.
 The formula is totalized to zero when the denominator is zero.

 Source: J. R. Bray and J. T. Curtis, *An Ordination of the Upland Forest Communities of Southern
 Wisconsin*, Ecological Monographs 27 (1957), 325–349, doi:10.2307/1942268; the finite-vector
 formula is given in the `vegan` reference for `vegdist`, method `bray`. -/
noncomputable def brayCurtis {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  (∑ i, |x i - y i|) / (∑ i, (x i + y i))

end MathlibExt.Probability
