/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoDenominationPostage

open MathlibExt.NumberTheory

example : twoStampRange 4 3 = 10 := by rw [twoStampRange_eq 4 3 (by decide) (by decide)]; decide

example : twoStampRange 4 4 = 10 := by rw [twoStampRange_eq 4 4 (by decide) (by decide)]; decide

example : twoStampRange 3 12 = 3 := by rw [twoStampRange_eq 3 12 (by decide) (by decide)]; decide

#print axioms twoStampRange_greatest
