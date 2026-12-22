/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CesaroMomentsOfThePrimeCountingStaircase

import Mathlib

example (x : ℕ) :
    (∫ t in (0 : ℝ)..x, (⌊t⌋₊.primeCounting : ℝ)) =
      ((∑ p ∈ x.primesLE, ((x : ℤ) - p) : ℤ) : ℝ) :=
  (MetaMathlibExt.cesaro_moments_of_the_prime_counting_staircase.1 x).1
