/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian

/-! # Tests for shifted circular Eulerian numbers -/

open MetaMathlibExt Polynomial

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian

-- The identity permutation of a single point is the unique circular permutation.
example : circularEulerian 1 0 = 1 := circularEulerian_eq_eulerian.1

-- The two cyclic permutations of three points have one and two excedances.
example : rAssociatedStirlingEulerian 0 2 0 = 1 := by
  have h := circularEulerian_eq_eulerian.2.1 3 1 (by decide) (by decide) (by decide)
  have hC := circularEulerian_small.2.2.1
  change rAssociatedStirlingEulerian 0 (3 - 1) (1 - 1) = 1
  rw [← h, hC]

example : rAssociatedStirlingEulerian 0 2 1 = 1 := by
  have h := circularEulerian_eq_eulerian.2.1 3 2 (by decide) (by decide) (by decide)
  have hC := circularEulerian_small.2.2.2
  change rAssociatedStirlingEulerian 0 (3 - 1) (2 - 1) = 1
  rw [← h, hC]

-- No permutation of two points has two excedances.
example : rAssociatedStirlingEulerian 0 2 2 = 0 := by
  have h := circularEulerian_eq_eulerian.2.1 3 3 (by decide) (by decide) (by decide)
  have hC : circularEulerian 3 3 = 0 := by decide
  change rAssociatedStirlingEulerian 0 (3 - 1) (3 - 1) = 0
  rw [← h, hC]

-- The circular Eulerian polynomial of three points is `X + X ^ 2`.
example : (∑ m ∈ Finset.range (3 + 1), (circularEulerian 3 m : ℤ[X]) * X ^ m) =
    X + X ^ 2 := by
  have hpoly := circularEulerian_eq_eulerian.2.2 3 (by decide)
  have hA0 : rAssociatedStirlingEulerian 0 2 0 = 1 := by
    have h := circularEulerian_eq_eulerian.2.1 3 1 (by decide) (by decide) (by decide)
    have hC := circularEulerian_small.2.2.1
    change rAssociatedStirlingEulerian 0 (3 - 1) (1 - 1) = 1
    rw [← h, hC]
  have hA1 : rAssociatedStirlingEulerian 0 2 1 = 1 := by
    have h := circularEulerian_eq_eulerian.2.1 3 2 (by decide) (by decide) (by decide)
    have hC := circularEulerian_small.2.2.2
    change rAssociatedStirlingEulerian 0 (3 - 1) (2 - 1) = 1
    rw [← h, hC]
  have hA2 : rAssociatedStirlingEulerian 0 2 2 = 0 := by
    have h := circularEulerian_eq_eulerian.2.1 3 3 (by decide) (by decide) (by decide)
    have hC : circularEulerian 3 3 = 0 := by decide
    change rAssociatedStirlingEulerian 0 (3 - 1) (3 - 1) = 0
    rw [← h, hC]
  rw [hpoly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hA0' : rAssociatedStirlingEulerian 0 (3 - 1) 0 = 1 := hA0
  have hA1' : rAssociatedStirlingEulerian 0 (3 - 1) 1 = 1 := hA1
  have hA2' : rAssociatedStirlingEulerian 0 (3 - 1) 2 = 0 := hA2
  rw [hA0', hA1', hA2']
  simp
  ring

-- The circular Eulerian polynomial of two points is `X`.
example : (∑ m ∈ Finset.range 3, (circularEulerian 2 m : ℤ[X]) * X ^ m) = X := by
  have hpoly := circularEulerian_eq_eulerian.2.2 2 (by decide)
  have hA0 : rAssociatedStirlingEulerian 0 1 0 = 1 := by
    have h := circularEulerian_eq_eulerian.2.1 2 1 (by decide) (by decide) (by decide)
    have hC : circularEulerian 2 1 = 1 := by decide
    change rAssociatedStirlingEulerian 0 (2 - 1) (1 - 1) = 1
    rw [← h, hC]
  have hA1 : rAssociatedStirlingEulerian 0 1 1 = 0 := by
    have h := circularEulerian_eq_eulerian.2.1 2 2 (by decide) (by decide) (by decide)
    have hC : circularEulerian 2 2 = 0 := by decide
    change rAssociatedStirlingEulerian 0 (2 - 1) (2 - 1) = 0
    rw [← h, hC]
  change (∑ m ∈ Finset.range (2 + 1), (circularEulerian 2 m : ℤ[X]) * X ^ m) = X
  rw [hpoly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hA0' : rAssociatedStirlingEulerian 0 (2 - 1) 0 = 1 := hA0
  have hA1' : rAssociatedStirlingEulerian 0 (2 - 1) 1 = 0 := hA1
  rw [hA0', hA1']
  simp

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian
