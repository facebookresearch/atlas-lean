/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FultonMorrisPisanoFixedPoint

open MetaMathlibExt MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibilityWanted

example : pisanoPeriod 1000 = 1500 := pisano_period_decimal.2.2 3 (by decide)

example : pisanoPeriod 25 = 100 := pisano_period_five_pow (e := 2) (by decide)
