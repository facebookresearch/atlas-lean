/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConstantTermZeroDensity

namespace MetaMathlibExt

open AddMonoidAlgebra

-- With P = x and Q = x⁻¹ the unique nonzero residue occurs at n = 1.
example :
    let e : Fin 1 → ℤ := fun _ => 1
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single e 1
    let Q : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single (-e) 1
    ({n : ℕ | (2 : ℤ) ∣ (P ^ n * Q).coeff 0} : Set ℕ).HasDensity 1 ∧
      ¬ IsUniformlyRecurrentSeq fun n => ((P ^ n * Q).coeff 0 : ZMod 2) := by
  intro e P Q
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h 0
  have hw : (2 : ℤ) ∣ (P ^ 1).coeff 0 := by simp [P, he, eq_comm]
  obtain ⟨hdensity, _, hall | hrec⟩ :=
    constantTerm_zero_density_mod_prime Nat.prime_two P ⟨1, hw⟩ Q
  · have h := hall 1
    norm_num [P, Q, single_mul_single] at h
  · exact ⟨hdensity, hrec⟩

-- With Q = p all residues vanish, independently of the density theorem.
example {r p : ℕ} (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (n : ℕ) :
    (p : ℤ) ∣ (P ^ n * single 0 (p : ℤ)).coeff 0 := by
  rw [coeff_mul_single_zero]
  exact dvd_mul_left _ _

-- Modulo three, P = -1 and Q = 1 give an alternating sequence. The block at 1
-- is (2, 1, 2), and the same block starts at 3, by direct coefficient computation.
example :
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := -1
    let s := fun n : ℕ => ((P ^ n * 1).coeff 0 : ZMod 3)
    s 1 = 2 ∧ s 2 = 1 ∧ s 3 = 2 ∧ SeqFactorOccursAt s 1 3 3 := by
  intro P s
  have hP : P ^ 2 = 1 := by simp [P]
  have hperiod (n : ℕ) : s (n + 2) = s n := by simp [s, pow_add, hP]
  have h1 : s 1 = 2 := by
    simpa [s, P] using (show (-1 : ZMod 3) = 2 by decide)
  have h2 : s 2 = 1 := by simp [s, hP]
  refine ⟨h1, h2, (hperiod 1).trans h1, seqFactorOccursAt_iff.mpr ?_⟩
  intro t _
  simpa only [show 3 + t = (1 + t) + 2 by omega] using hperiod (1 + t)

-- The empty factor occurs at any position, including at a positive shift.
example : SeqFactorOccursAt (fun n : ℕ => (n : ZMod 2)) 4 0 5 :=
  seqFactorOccursAt_iff.mpr fun t ht => (Nat.not_lt_zero t ht).elim

-- Public API client at p = 2, with a positive witness n₀ = 1.
example :
    IsRecurrentSeq fun n : ℕ =>
      (((1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ^ n * 1).coeff 0 : ZMod 2) :=
  isRecurrentSeq_constantTerm_mod_prime Nat.prime_two _ _
    ⟨1, Nat.one_pos, by norm_num⟩

end MetaMathlibExt
