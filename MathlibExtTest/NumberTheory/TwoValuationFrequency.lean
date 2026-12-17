/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoValuationFrequency

#check Nat.two_valuation_frequency Nat.prime_two Nat.prime_three (by decide) 1 1
#print axioms Nat.two_valuation_frequency
