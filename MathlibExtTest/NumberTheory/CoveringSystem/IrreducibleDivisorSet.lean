/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.CoveringSystem.IrreducibleDivisorSet

namespace MathlibExtTest.NumberTheory.IrreducibleDivisorSet

open MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted

private abbrev modulus : Fin 5 → ℕ := ![2, 3, 4, 6, 12]

private abbrev residue : Fin 5 → ℤ := ![0, 0, 1, 5, 7]

-- The divisor set of the first witness is the expected five-element set.
example : (12 : ℕ).divisors.erase 1 = {2, 3, 4, 6, 12} := by decide

-- Erdős's explicit cover for n = 12. Checking one full period suffices.
private theorem fixed_cover : Int.IsCoveringSystem (Int.indexedCoveringClasses modulus residue) := by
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
private theorem missed_in_period : ∀ (a₂ : Fin 2) (a₃ : Fin 3) (a₄ : Fin 4) (a₆ : Fin 6)
    (a₁₂ : Fin 12) (missing : Fin 5), ∃ x : Fin 12, ∀ i : Fin 5, i ≠ missing →
      (x : ℕ) % modulus i ≠ ![(a₂ : ℕ), (a₃ : ℕ), (a₄ : ℕ), (a₆ : ℕ), (a₁₂ : ℕ)] i := by
  decide +kernel

-- Construct the actual covering-set predicate from the fixed cover and the exhaustive
-- obstruction; the residues on a proper subset need not agree with those in the cover.
example : IsIrreducibleCoveringSet ((12 : ℕ).divisors.erase 1) := by
  let S := (12 : ℕ).divisors.erase 1
  have hmods : Finset.univ.image modulus = S := by decide
  have hmem (i : Fin 5) : modulus i ∈ S :=
    hmods ▸ Finset.mem_image_of_mem modulus (Finset.mem_univ i)
  have hrepr (m : ℕ) (hm : m ∈ S) : ∃ i : Fin 5, modulus i = m := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmods.symm ▸ hm)
    exact ⟨i, hi⟩
  have hgt : ∀ i : Fin 5, 1 < modulus i := by decide
  let a (m : ℕ) : ℤ := if m = 4 then 1 else if m = 6 then 5 else if m = 12 then 7 else 0
  have ha : ∀ i : Fin 5, a (modulus i) = residue i := by decide
  refine isIrreducibleCoveringSet_iff.mpr ⟨isCoveringSet_iff.mpr ⟨?_, a, ?_⟩, ?_⟩
  · intro m hm
    obtain ⟨i, rfl⟩ := hrepr m hm
    exact hgt i
  · intro z
    obtain ⟨i, hi⟩ := (Int.indexedCoveringClasses_isCoveringSystem_iff _ _).mp fixed_cover z
    exact ⟨modulus i, hmem i, (ha i).symm ▸ hi⟩
  · intro d hd hcov
    obtain ⟨_, b, hb⟩ := isCoveringSet_iff.mp hcov
    obtain ⟨missing, rfl⟩ := hrepr d hd
    have hp (i : Fin 5) : 0 < (modulus i : ℤ) := by exact_mod_cast (zero_lt_one.trans (hgt i))
    let rem (i : Fin 5) : Fin (modulus i) :=
      ⟨(b (modulus i) % (modulus i : ℤ)).toNat, by
        have h₁ := Int.emod_nonneg (b (modulus i)) (hp i).ne'
        have h₂ := Int.emod_lt_of_pos (b (modulus i)) (hp i)
        omega⟩
    obtain ⟨x, hx⟩ := missed_in_period (rem 0) (rem 1) (rem 2) (rem 3) (rem 4) missing
    have hvec (i : Fin 5) :
        ![(rem 0 : ℕ), (rem 1 : ℕ), (rem 2 : ℕ), (rem 3 : ℕ), (rem 4 : ℕ)] i = rem i := by
      fin_cases i <;> rfl
    obtain ⟨m, hm, hcong⟩ := hb (x : ℕ)
    obtain ⟨i, rfl⟩ := hrepr m (Finset.mem_erase.mp hm).2
    have hi : i ≠ missing := fun h => (Finset.mem_erase.mp hm).1 (congrArg modulus h)
    have hrem : ((rem i : ℕ) : ℤ) = b (modulus i) % (modulus i : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (hp i).ne')
    have he : (((x : ℕ) % modulus i : ℕ) : ℤ) = ((rem i : ℕ) : ℤ) := by
      rw [Int.natCast_emod, hrem]
      exact hcong
    apply hx i hi
    rw [hvec]
    exact_mod_cast he

-- The same divisor set is the first case of the public odd-prime family.
example : IsIrreducibleCoveringSet ((12 : ℕ).divisors.erase 1) :=
  isIrreducibleCoveringSet_divisors_two_pow_mul (p := 3) (by decide) (by decide)

-- The proved result is available under its original public name.
example : divisorsIrreducibleCoveringInfinitelyOften :=
  divisorsIrreducibleCoveringInfinitelyOften_holds

end MathlibExtTest.NumberTheory.IrreducibleDivisorSet
