/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionFibStepGFMixedTriple

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFibStepGFMixedTriple

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

-- Fibonacci and tribonacci factors with a tribonacci third factor.
example : PowerSeries.X ^ 2 * fibStepGF 2 * fibStepGF 3 * fibStepGF 3 =
    fibStepGF 3 * fibStepGF 3 - fibStepGF 3 * fibStepGF 2 :=
  fibStepGF_mixed_triple 2 3 (by decide) (by decide)

-- One-step and Fibonacci factors with a Fibonacci third factor.
example : PowerSeries.X * fibStepGF 1 * fibStepGF 2 * fibStepGF 2 =
    fibStepGF 2 * fibStepGF 2 - fibStepGF 2 * fibStepGF 1 := by
  simpa only [pow_one] using fibStepGF_mixed_triple (m := 1) (p := 2) (by decide) (by decide)

-- Fibonacci and tribonacci factors with a pentanacci third factor, independent of `m` and `m + 1`.
example : PowerSeries.X ^ 2 * fibStepGF 2 * fibStepGF 3 * fibStepGF 5 =
    fibStepGF 5 * fibStepGF 3 - fibStepGF 5 * fibStepGF 2 :=
  fibStepGF_mixed_triple 2 5 (by decide) (by decide)

-- Tribonacci and tetranacci factors with a one-step third factor, below `m`.
example : PowerSeries.X ^ 3 * fibStepGF 3 * fibStepGF 4 * fibStepGF 1 =
    fibStepGF 1 * fibStepGF 4 - fibStepGF 1 * fibStepGF 3 :=
  fibStepGF_mixed_triple 3 1 (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFibStepGFMixedTriple
