/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddPowerSumTriangular

open MetaMathlibExt Finset

example : 21 ∣ ∑ j ∈ range 7, j^5 :=
  triangular_dvd_odd_power_sum 6 5 (by decide) (by decide)
