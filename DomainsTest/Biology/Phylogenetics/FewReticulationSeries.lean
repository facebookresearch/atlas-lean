/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationSeries
import Mathlib.Tactic.NormNum

open PhylogeneticNetwork PowerSeries

-- One reticulation and three leaves: the normalized coefficients scale to 21 and 3.
example : 6 * coeff 7 (fewReticulationSeries false 0) = 21 := by
  rw [coeff_fewReticulationSeries_odd false 0 3 (by decide) (by decide)]
  norm_num [rationalFactor, polynomialFactor, Nat.centralBinom, Nat.choose]

example : 6 * coeff 7 (fewReticulationSeries true 0) = 3 := by
  rw [coeff_fewReticulationSeries_odd true 0 3 (by decide) (by decide)]
  norm_num [rationalFactor, polynomialFactor, Nat.centralBinom, Nat.choose]

-- The first nonzero normal entry printed for k=3 (five leaves, fifteen vertices).
example : 120 * coeff 15 (fewReticulationSeries true 2) = 1920 := by
  rw [coeff_fewReticulationSeries_odd true 2 7 (by decide) (by decide)]
  norm_num [rationalFactor, polynomialFactor, Nat.centralBinom, Nat.choose]

-- Outside its stated range the k=3 normal expression would give a negative coefficient.
example : rationalFactor true 2 1 - 2 * polynomialFactor true 2 1 = -(55/16) := by
  norm_num [rationalFactor, polynomialFactor]
