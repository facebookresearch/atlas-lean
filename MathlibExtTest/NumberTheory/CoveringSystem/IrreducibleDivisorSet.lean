/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.NumberTheory.CoveringSystem.IrreducibleDivisorSet

namespace MathlibExtTest.NumberTheory.IrreducibleDivisorSet

open MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted

private abbrev modulus : Fin 5 → ℕ := ![2, 3, 4, 6, 12]

private abbrev residue : Fin 5 → ℤ := ![0, 0, 1, 5, 7]

-- The divisor set of the first witness is the expected five-element set.
example : (12 : ℕ).divisors.erase 1 = {2, 3, 4, 6, 12} := by decide

-- Erdős's explicit cover for n = 12. Checking one full period suffices.
example : Int.IsCoveringSystem (Int.indexedCoveringClasses modulus residue) := by
  rw [Int.indexedCoveringClasses_isCoveringSystem_iff]
  intro z
  have hperiod : ∀ x : Fin 12, ∃ i : Fin 5, ((x : ℕ) : ℤ) ≡ residue i [ZMOD (modulus i : ℤ)] := by
    decide
  have hdvd : ∀ i : Fin 5, modulus i ∣ 12 := by decide
  have h0 := Int.emod_nonneg z (by decide : (12 : ℤ) ≠ 0)
  have h12 := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 12)
  let x : Fin 12 := ⟨(z % 12).toNat, by omega⟩
  obtain ⟨i, hi⟩ := hperiod x
  have hx : ((x : ℕ) : ℤ) = z % 12 := Int.toNat_of_nonneg h0
  exact ⟨i, ((Int.mod_modEq z 12).symm.of_dvd (by exact_mod_cast hdvd i)).trans (hx ▸ hi)⟩

-- Independent exhaustive residue check: after deleting any one of the five moduli, every
-- reassignment of residues misses some integer in [0, 12). It therefore excludes all proper subsets.
set_option maxHeartbeats 1000000 in
example : ∀ (a₂ : Fin 2) (a₃ : Fin 3) (a₄ : Fin 4) (a₆ : Fin 6) (a₁₂ : Fin 12)
    (missing : Fin 5), ∃ x : Fin 12, ∀ i : Fin 5, i ≠ missing →
      (x : ℕ) % modulus i ≠ ![(a₂ : ℕ), (a₃ : ℕ), (a₄ : ℕ), (a₆ : ℕ), (a₁₂ : ℕ)] i := by
  decide +kernel

-- The proved result is available under its original public name.
example : divisorsIrreducibleCoveringInfinitelyOften :=
  divisorsIrreducibleCoveringInfinitelyOften_holds

end MathlibExtTest.NumberTheory.IrreducibleDivisorSet
