/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PowerSeries.BinomialNumeratorCoefficients

open PowerSeries

example : coeff 3 (twoBinomialPower (-(1/2))) = 5/2 := by
  rw [coeff_twoBinomialPower_neg_half]
  decide

example : numeratorDifferences [0, 0, 1] (fun j => (j : ℚ)^2) = 1/2 := by decide
