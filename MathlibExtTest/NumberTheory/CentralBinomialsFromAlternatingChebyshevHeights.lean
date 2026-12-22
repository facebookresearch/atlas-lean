/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomialsFromAlternatingChebyshevHeights

import Mathlib

example (n : ℕ) : (∏ j ∈ Finset.Icc 1 n, (n / j).lcmUpto) = n.factorial :=
  MetaMathlibExt.central_binomials_from_alternating_chebyshev_heights.1 n
