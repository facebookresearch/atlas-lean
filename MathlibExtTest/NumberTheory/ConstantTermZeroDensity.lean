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

-- With the nonzero constant Q = p every residue is zero, and the all-zero sequence is
-- uniformly recurrent, so the theorem gives the identically-zero alternative.
example {r p : ℕ} (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hP : ∃ n, (p : ℤ) ∣ (P ^ n).coeff 0) :
    ∀ n, (p : ℤ) ∣ (P ^ n * single 0 (p : ℤ)).coeff 0 := by
  apply (constantTerm_zero_density_mod_prime hp P hP (single 0 (p : ℤ))).2.2.resolve_right
  apply not_not.mpr
  have hs : (fun n : ℕ => ((P ^ n * single 0 (p : ℤ)).coeff 0 : ZMod p)) =
      fun _ => (0 : ZMod p) := by
    funext n
    rw [coeff_mul_single_zero]
    simp
  exact hs.symm ▸ isUniformlyRecurrentSeq_const 0

-- For P = 1 + x and R = 1 + x⁻¹, the terms at exponent zero in P² R are 1, x·x⁻¹,
-- and x·x⁻¹ again. The separated product of constant terms is 1, so 3 ≡ 1 modulo 2.
example :
    let e : Fin 1 → ℤ := fun _ => 1
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := 1 + single e 1
    let R : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := 1 + single (-e) 1
    (P ^ 2 * R).coeff 0 = 3 ∧ P.coeff 0 * R.coeff 0 = 1 ∧
      (P ^ 2 * R).coeff 0 ≡ P.coeff 0 * R.coeff 0 [ZMOD 2] := by
  intro e P R
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h 0
  have hee : e + e ≠ 0 := fun h => by simpa [e] using congrFun h 0
  have hL : (P ^ 2 * R).coeff 0 = 3 := by
    norm_num [P, R, pow_two, add_mul, mul_add, single_mul_single, he, hee, eq_comm]
  have hR : P.coeff 0 * R.coeff 0 = 1 := by
    norm_num [P, R, he, eq_comm]
  exact ⟨hL, hR, hL ▸ hR ▸ (by decide : (3 : ℤ) ≡ 1 [ZMOD 2])⟩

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
  funext t
  simpa only [show 3 + (t : ℕ) = (1 + (t : ℕ)) + 2 by omega] using hperiod (1 + t)

-- The empty factor occurs at any position, including at a positive shift.
example : SeqFactorOccursAt (fun n : ℕ => (n : ZMod 2)) 4 0 5 :=
  seqFactorOccursAt_iff.mpr (funext fun t => t.elim0)

-- The initial value 1 never repeats, so this sequence is not recurrent.
example : ¬ IsRecurrentSeq (fun n : ℕ => if n = 0 then (1 : ZMod 2) else 0) := by
  intro h
  obtain ⟨j, hj, heq⟩ := h.exists_pos_shift_eq 0
  simp [Nat.ne_of_gt hj] at heq

-- Public API client at p = 2, with a positive witness n₀ = 1.
example :
    IsRecurrentSeq fun n : ℕ =>
      (((1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ^ n * 1).coeff 0 : ZMod 2) :=
  isRecurrentSeq_constantTerm_mod_prime Nat.prime_two _ _
    ⟨1, Nat.one_pos, by norm_num⟩

-- For Pt = x + x⁻¹ + 2, the square differs from the dilation by 4(x + x⁻¹ + 1).
-- The first constant term is 2 (zero mod 2 but not mod 4); the cube has constant term 20.
example :
    let e : Fin 1 → ℤ := fun _ => 1
    let Pt : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single e 1 + single (-e) 1 + single 0 2
    Pt.coeff 0 = 2 ∧ (Pt ^ 3).coeff 0 = 20 ∧
      ({n : ℕ | (2 : ℤ) ^ 2 ∣ (Pt ^ n * 1).coeff 0} : Set ℕ).HasDensity 1 := by
  intro e Pt
  have h₁ : Pt.coeff 0 = 2 := by
    norm_num [Pt, e, funext_iff]
  have h₃ : (Pt ^ 3).coeff 0 = 20 := by
    norm_num [Pt, e, pow_succ, add_mul, mul_add, single_mul_single, funext_iff,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  have hsq : Pt ^ 2 = mapDomain (fun j => (2 : ℕ) • j) Pt +
      (single e 4 + single (-e) 4 + single 0 4) := by
    ext j
    simp only [Pt, pow_two, mapDomain_add, mapDomain_single, add_mul, mul_add,
      single_mul_single, two_nsmul, add_neg_cancel, neg_add_cancel, zero_add, add_zero,
      coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hPt (j : Fin 1 → ℤ) :
      (Pt ^ 2).coeff j ≡ (mapDomain (fun j => (2 : ℕ) • j) Pt).coeff j [ZMOD (2 : ℤ) ^ 2] := by
    rw [hsq]
    classical
    simp only [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply, Int.ModEq]
    split_ifs <;> omega
  exact ⟨h₁, h₃, constantTerm_tilde_zero_density Nat.prime_two Pt hPt
    ⟨1, by simp [h₁]⟩ 1⟩

-- At exponent a = 0 the modulus is 1, so the zero set is independently all of ℕ.
example {r : ℕ} (Pt Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    ({n : ℕ | (2 : ℤ) ^ 0 ∣ (Pt ^ n * Q).coeff 0} : Set ℕ).HasDensity 1 := by
  have hs : ({n : ℕ | (2 : ℤ) ^ 0 ∣ (Pt ^ n * Q).coeff 0} : Set ℕ) = Set.univ := by
    ext n
    simp
  rw [hs]
  exact Set.HasDensity.univ_nat_hasDensity_one

-- The same boundary case through the public API, with a vanishing witness at n = 1.
example {r : ℕ} (Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    ({n : ℕ | (2 : ℤ) ^ 0 ∣ ((0 : AddMonoidAlgebra ℤ (Fin r → ℤ)) ^ n * Q).coeff 0} :
      Set ℕ).HasDensity 1 :=
  constantTerm_tilde_zero_density Nat.prime_two 0 (fun _ => by simp [Int.ModEq])
    ⟨1, by simp⟩ Q

-- Modulo two this sequence is constant, while modulo four it has period two.
-- The two distinct residues check that the return is at the full prime power.
example :
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := -1
    let s := fun n : ℕ => ((P ^ n * 1).coeff 0 : ZMod 4)
    s 0 = 1 ∧ s 1 = 3 ∧ (∀ n, s (n + 2) = s n) ∧ IsRecurrentSeq s := by
  intro P s
  have hP : P ^ 2 = 1 := by simp [P]
  refine ⟨by simp [s], ?_, fun n => by simp [s, pow_add, hP], ?_⟩
  · simpa [s, P] using (show (-1 : ZMod 4) = 3 by decide)
  · exact isRecurrentSeq_constantTerm_mod_primePow Nat.prime_two (a := 2) (by decide) P 1
      ⟨1, Nat.one_pos, by norm_num [P]⟩

end MetaMathlibExt
