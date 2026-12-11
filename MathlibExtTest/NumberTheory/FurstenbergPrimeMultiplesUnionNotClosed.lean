/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FurstenbergPrimeMultiplesUnionNotClosed

open MetaMathlibExt

example : ∃ T : TopologicalSpace ℤ, letI := T
    ¬IsClosed (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) := by
  obtain ⟨T,_,_,_,_,_,h⟩ := furstenberg_prime_multiples_union_not_closed
  exact ⟨T,h⟩
