/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.DistanceDistribution
import Mathlib.Data.Fin.VecNotation

namespace Cslib.CodingTheory

-- The code is not linear. The two unordered pairs at distance 1 contribute
-- four ordered pairs, and the pair at distance 2 contributes two ordered pairs.
private def code : Finset (Fin 2 → ZMod 2) := {![0, 0], ![0, 1], ![1, 1]}

example : distanceDistribution code 0 = 1 := by decide +kernel

example : distanceDistribution code 1 = 4 / 3 := by decide +kernel

example : distanceDistribution code 2 = 2 / 3 := by decide +kernel

example : distanceDistribution code 3 = 0 := by decide +kernel

-- The nonzero coefficient at distance one witnesses that the minimum distance is less than two.
example : ¬ ∀ x ∈ code, ∀ y ∈ code, x ≠ y → 2 ≤ hammingDist x y := by
  intro h
  exact (by decide +kernel : distanceDistribution code 1 ≠ 0)
    ((distanceDistribution_vanish_iff code 2).mpr h 1 (by decide) (by decide))

-- The empty code has no diagonal pair, even in positive ambient dimension.
example : distanceDistribution (∅ : Finset (Fin 2 → ZMod 2)) 0 = 0 := by decide +kernel

open scoped BigOperators

example : ∑ i ∈ Finset.range 3, distanceDistribution (∅ : Finset (Fin 2 → ZMod 2)) i = 0 := by
  simpa only [Finset.card_empty, Nat.cast_zero] using
    (sum_distanceDistribution (∅ : Finset (Fin 2 → ZMod 2)))

example (d : ℕ) :
    ∀ i, 0 < i → i < d → distanceDistribution (∅ : Finset (Fin 2 → ZMod 2)) i = 0 :=
  (distanceDistribution_vanish_iff ∅ d).mpr (by simp)

-- The zero-length code still has its diagonal pair, and no positive fiber.
example : distanceDistribution ({0} : Finset (Fin 0 → ZMod 2)) 0 = 1 := by decide +kernel

example : distanceDistribution ({0} : Finset (Fin 0 → ZMod 2)) 1 = 0 := by decide +kernel

end Cslib.CodingTheory
