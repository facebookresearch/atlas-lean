/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.InitialQuadraticResidues

-- Unlike finding one suitable prime, the assertion gives primes beyond any prescribed bound.
example (B : ℕ) : ∃ p > B, p.Prime ∧ IsSquare (2 : ZMod p) ∧ IsSquare (3 : ZMod p) := by
  obtain ⟨p, hp, hB⟩ := Set.infinite_iff_exists_gt.mp
    (Nat.infinite_prime_initial_squares (k := 3) (by decide)) B
  exact ⟨p, hB, hp.1, by simpa using hp.2.2.2 2 (by decide) (by decide),
    by simpa using hp.2.2.2 3 (by decide) (by decide)⟩
