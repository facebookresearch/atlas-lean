/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Main
public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Modulus

/-!
# Correctness of the AKS test

The AKS test accepts exactly the primes (Agrawal, Kayal and Saxena, Theorem 4.1).
-/

public section

namespace Cslib.Algorithms.Lean.AKS

theorem aksTest_iff_prime (n : ℕ) : aksTest n = true ↔ n.Prime := by
  sorry

end Cslib.Algorithms.Lean.AKS
