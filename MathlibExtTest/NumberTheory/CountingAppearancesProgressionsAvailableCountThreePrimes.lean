/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableCountThreePrimes

/-! # Tests for available integers for three distinct primes -/

namespace MathlibExtTest.NumberTheory.CountingAppearancesProgressionsAvailableCountThreePrimes

open MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted

-- The determinant is `p q s - p - q - s + 2`, as in the proof of Lemma 6.
example (p q s : ℕ) (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (hpq : p ≠ q)
    (hps : p ≠ s) (hqs : q ≠ s) (r : Fin 3 → ℕ) :
    (availableCount ![p, q, s] r : ℤ) = p * q * s - p - q - s + 2 := by
  rw [availableCount_three_primes p q s hp hq hs hpq hps hqs r]
  refine (Matrix.det_fin_three (R := ℤ)
    (fun i j => if i = j then (((![p, q, s] : Fin 3 → ℕ) i : ℕ) : ℤ) else 1)).trans ?_
  simp
  ring

-- For 3, 5 and 7 with residues 1, 2 and 3, direct evaluation gives `105 - 15 + 2 = 92`.
example : availableCount ![3, 5, 7] ![1, 2, 3] = 92 := by decide

-- The theorem gives the same count for every choice of residues.
example (r : Fin 3 → ℕ) : (availableCount ![3, 5, 7] r : ℤ) = 92 := by
  rw [availableCount_three_primes 3 5 7 Nat.prime_three Nat.prime_five (by decide) (by decide)
    (by decide) (by decide) r]
  exact (Matrix.det_fin_three (R := ℤ)
    (fun i j => if i = j then (((![3, 5, 7] : Fin 3 → ℕ) i : ℕ) : ℤ) else 1)).trans
    (by decide)

end MathlibExtTest.NumberTheory.CountingAppearancesProgressionsAvailableCountThreePrimes
