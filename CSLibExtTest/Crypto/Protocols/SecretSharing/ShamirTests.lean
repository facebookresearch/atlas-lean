/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.Protocols.SecretSharing.Shamir
import Batteries.Tactic.Lint
import Mathlib.Algebra.Field.ZMod

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def pairParams : Params (ZMod 5) (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point := ![1, 2]
  point_injective := by unfold Function.Injective; decide
  point_nonzero := by decide

-- With both parties present, the weights at points 1 and 2 are 2 and -1 modulo 5.
example (z : ZMod 5) (r : Randomness pairParams) :
    z = 2 * (scheme pairParams).share r z 0 + 4 * (scheme pairParams).share r z 1 := by
  obtain ⟨_, hshare, _, hrec⟩ := (shamirThresholdSecretSharing pairParams).2.2.1 z r
  have h := (hrec Finset.univ (by decide)).2
  have h₀ : (∏ j ∈ (Finset.univ : Finset (Fin 2)).erase 0,
      pairParams.point j / (pairParams.point j - pairParams.point 0)) = 2 := by
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton]
    exact (div_eq_iff (by decide)).2 (by decide)
  have h₁ : (∏ j ∈ (Finset.univ : Finset (Fin 2)).erase 1,
      pairParams.point j / (pairParams.point j - pairParams.point 1)) = 4 := by
    rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton]
    exact (div_eq_iff (by decide)).2 (by decide)
  simpa only [Fin.sum_univ_two, h₀, h₁, ← hshare] using h

-- One party is just below the reconstruction threshold, even for distinct secrets.
example : viewDistOf (scheme pairParams).gen (scheme pairParams).share {0} 1 =
    viewDistOf (scheme pairParams).gen (scheme pairParams).share {0} 4 :=
  (shamirThresholdSecretSharing pairParams).2.2.2.2 {0} (by decide) 1 4

end Cslib.Crypto.Protocols.SecretSharing.Shamir

#print axioms Cslib.Crypto.Protocols.SecretSharing.Shamir.shamirThresholdSecretSharing
#lint only unusedArguments in CSLibExt.Crypto.Protocols.SecretSharing.Shamir
#lint only unusedArguments
