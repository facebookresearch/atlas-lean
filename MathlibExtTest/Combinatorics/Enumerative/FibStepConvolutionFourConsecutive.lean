/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFourConsecutive

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

-- Values from the recurrence in the paper, starting at index zero.
private abbrev fib (j : ℕ) : ℤ := ([0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144] : List ℤ).getD j 0
private abbrev trib (j : ℕ) : ℤ :=
  ([0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504] : List ℤ).getD j 0
private abbrev tetra (j : ℕ) : ℤ :=
  ([0, 1, 1, 2, 4, 8, 15, 29, 56, 108, 208, 401, 773] : List ℤ).getD j 0
private abbrev penta (j : ℕ) : ℤ :=
  ([0, 1, 1, 2, 4, 8, 16, 31, 61, 120, 236, 464, 912] : List ℤ).getD j 0

-- Enumerate four-part compositions by splitting into pairs and then splitting each pair.
private def pairSum (f g : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t, f ij.1 * g ij.2

-- At n = 10 the only nonzero composition is (1, 1, 1, 1); the difference sum uses j = 6.
example : pairSum (pairSum fib trib) (pairSum tetra penta) 4 = 1 := by decide
example : ∑ j ∈ Finset.range 11, (penta j - tetra j) * (trib (10 - j) - fib (10 - j)) = 1 := by
  decide

-- At n = 12 the composition sum contributes 8 + 6 and the difference sum contributes 5 + 4 + 5.
example : pairSum (pairSum fib trib) (pairSum tetra penta) 6 = 14 := by decide
example : ∑ j ∈ Finset.range 13, (penta j - tetra j) * (trib (12 - j) - fib (12 - j)) = 14 := by
  decide

example : compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4, fibStep 5] i k) 4 =
    ∑ j ∈ Finset.range 11, (fibStep 5 j - fibStep 4 j) *
      (fibStep 3 (10 - j) - fibStep 2 (10 - j)) :=
  compProdSum_four_consecutive 2 10 (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFourConsecutive
