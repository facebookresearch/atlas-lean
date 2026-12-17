/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointsPermEGFIterateDerivative

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointsPermEGFIterateDerivative

-- The case `s = 0`: the `0`-fixed-points permutations are the fixed-point-free ones, and their
-- excedance series over `ℚ` is `A(x, u) exp(-u)`.
example (x : ℚ) :
    permExcedanceCycleEGF
        (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 0) ∧ FirstPointsInDistinctCycles 0 n σ) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp ℚ) := by
  simpa using fixedPointsPermEGF_iterate_derivative x 0

-- Two special points, over the polynomial ring `ℚ[X]` with `x = X`.
example :
    (PowerSeries.derivative (R := Polynomial ℚ))^[2]
        (permExcedanceCycleEGF (FirstPointsInDistinctCycles 2) Polynomial.X 1) =
      (permExcedanceCycleEGF (fun _ _ => True) Polynomial.X 1 *
          PowerSeries.subst (PowerSeries.C (Polynomial.X - 1) * PowerSeries.X)
            (PowerSeries.exp (Polynomial ℚ))) ^ 2 *
        permExcedanceCycleEGF (fun _ _ => True) Polynomial.X 1 :=
  permEGF_firstPoints_iterate_derivative Polynomial.X 2

-- The family itself on three points with one special point: the two `3`-cycles and the
-- transposition of `1` and `2` are the permutations whose only possible fixed point is `0`.
example : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) =>
    (∀ i : Fin 3, σ i = i → (i : ℕ) < 1) ∧ FirstPointsInDistinctCycles 1 3 σ)).card = 3 := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointsPermEGFIterateDerivative
