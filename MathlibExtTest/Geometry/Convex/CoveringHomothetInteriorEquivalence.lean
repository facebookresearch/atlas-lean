/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.CoveringHomothetInteriorEquivalence

/-! Test both uses of the equivalence at concrete dimension bounds. -/

namespace ConvexCovering

example
    (homothets : ∀ n : ℕ, 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
      ∃ q : ℕ, q ≤ 2 ^ n ∧ CoveredBySmallerPositiveHomothets K q)
    (K : Set (EuclideanSpace ℝ (Fin 1))) (hK : IsConvexBody K) :
    CoveredByInteriorTranslates K 2 :=
  homothetInteriorTranslateFormulationsEquivalent.mp homothets 1 (Nat.zero_lt_succ _) K hK

example (translates : ∀ n : ℕ, 0 < n → UniformInteriorTranslateBound n (2 ^ n))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : IsConvexBody K) :
    ∃ q : ℕ, q ≤ 4 ∧ CoveredBySmallerPositiveHomothets K q :=
  homothetInteriorTranslateFormulationsEquivalent.mpr translates 2 (Nat.zero_lt_succ _) K hK

end ConvexCovering
