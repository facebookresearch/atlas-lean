/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Geometry.EuclideanPrefixBounds

@[expose] public section

open Filter

namespace MathlibExt.Geometry.EuclideanPrefixBounds

/-- Banaszczyk's signed-series bound asks for one positive real constant `C` such that,
for all sufficiently large dimensions `d`, the supremum over sequence lengths of the
Euclidean signed-series constants is at most `C * √d`. No rearrangement or zero-sum
constraint is part of the signed-series constant. This declaration is a proof target.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), §2, (2.1), p. 303,
https://doi.org/10.1002/rsa.20373. -/
theorem_wanted euclidean_signedSeries_sqrt_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      signedSeriesConstant d ≤ ENNReal.ofReal (C * Real.sqrt (d : ℝ))

/-- Banaszczyk's Euclidean Steinitz bound asks for one positive real constant `C` such that,
for all sufficiently large dimensions `d`, the supremum over sequence lengths of the
zero-sum rearrangement constants is at most `C * √d`. This declaration is a proof target.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), §3, (3.1), p. 308,
https://doi.org/10.1002/rsa.20373. -/
theorem_wanted euclidean_steinitz_sqrt_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      steinitzConstant d ≤ ENNReal.ofReal (C * Real.sqrt (d : ℝ))

end MathlibExt.Geometry.EuclideanPrefixBounds
