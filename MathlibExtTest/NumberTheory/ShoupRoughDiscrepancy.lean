/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShoupRoughDiscrepancy

open MathlibExt.NumberTheory

#print axioms rough_count_euler_discrepancy

-- There are no sieving primes when the real cutoff is below two.
example : Nat.primesLE 1 = ∅ := by decide +kernel
