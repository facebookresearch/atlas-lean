/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.Power2RoundDecompose

/-!
# Joint rounding with an admissible Decompose radix (tests)

At the odd prime modulus `17` with admissible radix `4 = 2 * 2`, every case of
`power2Round_decompose_spec` is exercised on concrete instances: Power2Round on and off the
positive tie endpoint, Decompose away from wraparound, at wraparound, reaching the corrected
low endpoint, and on the centered tie of the low part, the quotient bound, the output bounds
with modular reconstruction (wraparound at `r = 16`, low endpoint `-γ₂` at `r = 15`), and the
polynomial and length-two vector lifts on the representatives `X` and `C 5`.

Sources: Léo Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*,
IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018(1), §2.4,
https://doi.org/10.13154/tches.v2018.i1.238-268; National Institute of Standards and Technology,
*Module-Lattice-Based Digital Signature Standard*, FIPS 204 (2024), §7.4, Algorithms 35–38,
https://doi.org/10.6028/NIST.FIPS.204.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.Power2RoundDecompose

open Cslib.Crypto.Signatures.MLDSA
open Polynomial

private instance : NeZero 17 := ⟨by decide⟩

private instance : NeZero 4 := ⟨by decide⟩

private instance : Fact (1 < 17) := ⟨by decide⟩

/-- The joint spec at `q = 17` and `α = 4 = 2 * 2`. -/
private theorem spec_17_4 :
    (∀ (d : ℕ) (r : ZMod 17) (hi lo : ℤ),
      power2Round d r = (hi, lo) ↔
        (r.val : ℤ) = hi * (2 ^ d : ℤ) + lo ∧
          lo * 2 ∈ Set.Ioc (-(2 ^ d : ℤ)) (2 ^ d)) ∧
    (∀ r : ZMod 17, ∃ hi lo : ℤ,
      (r.val : ℤ) = hi * 4 + lo ∧ lo ∈ Set.Ioc (-(2 : ℤ)) 2 ∧
        decompose 4 r =
          if (r.val : ℤ) - lo = (17 : ℤ) - 1 then (0, lo - 1) else (hi, lo)) ∧
    (2 ≤ (17 - 1) / 4) ∧
    (∀ r : ZMod 17,
      (0 ≤ (decompose 4 r).1 ∧ (decompose 4 r).1 < ((17 : ℤ) - 1) / 4) ∧
        (decompose 4 r).2 ∈ Set.Icc (-(2 : ℤ)) 2 ∧
        (((decompose 4 r).1 * 4 + (decompose 4 r).2 : ℤ) : ZMod 17) = r) ∧
    (∀ (d : ℕ) (p : (ZMod 17)[X]) (j : Fin 256),
      power2RoundCoeffs d (AdjoinRoot.mk _ p) j =
        power2Round d ((p %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (p : (ZMod 17)[X]) (j : Fin 256),
      decomposeCoeffs 4 (AdjoinRoot.mk _ p) j =
        decompose 4 ((p %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (k d : ℕ) (v : Fin k → (ZMod 17)[X]) (i : Fin k) (j : Fin 256),
      power2RoundVector d (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
        power2Round d (((v i) %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (k : ℕ) (v : Fin k → (ZMod 17)[X]) (i : Fin k) (j : Fin 256),
      decomposeVector 4 (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
        decompose 4 (((v i) %ₘ (X ^ 256 + 1)).coeff j)) :=
  power2Round_decompose_spec (q := 17) (α := 4) (by decide) ⟨8, rfl⟩ 2 rfl (by decide)
    (by decide)

/-- Power2Round at the positive tie endpoint: `6 = 1 * 4 + 2`. -/
private theorem power2Round_tie : power2Round 2 (6 : ZMod 17) = (1, 2) := by
  obtain ⟨hpow, -, -, -, -, -, -, -⟩ := spec_17_4
  exact (hpow 2 (6 : ZMod 17) 1 2).mpr ⟨by decide, by decide⟩

/-- Power2Round off the tie: `7 = 2 * 4 - 1`. -/
private theorem power2Round_offtie : power2Round 2 (7 : ZMod 17) = (2, -1) := by
  obtain ⟨hpow, -, -, -, -, -, -, -⟩ := spec_17_4
  exact (hpow 2 (7 : ZMod 17) 2 (-1)).mpr ⟨by decide, by decide⟩

/-- Power2Round of one: `1 = 0 * 4 + 1`. -/
private theorem power2Round_one : power2Round 2 (1 : ZMod 17) = (0, 1) := by
  obtain ⟨hpow, -, -, -, -, -, -, -⟩ := spec_17_4
  exact (hpow 2 (1 : ZMod 17) 0 1).mpr ⟨by decide, by decide⟩

/-- Decompose away from wraparound: `5 = 1 * 4 + 1` and `5 - 1 ≠ 16`. -/
private theorem decompose_normal : decompose 4 (5 : ZMod 17) = (1, 1) := by
  obtain ⟨-, hparts, -, -, -, -, -, -⟩ := spec_17_4
  obtain ⟨hi, lo, hx, hlo, hdecomp⟩ := hparts (5 : ZMod 17)
  have hval : (5 : ZMod 17).val = 5 := by decide
  simp only [hval] at hx hdecomp
  obtain ⟨hl, hu⟩ := hlo
  have hpair : hi = 1 ∧ lo = 1 := by omega
  have hcond : ((5 : ℕ) : ℤ) - lo ≠ (17 : ℤ) - 1 := by omega
  rw [ite_eq_right hcond] at hdecomp
  rw [hdecomp, hpair.1, hpair.2]

/-- Decompose at wraparound: `16 = 4 * 4 + 0` and `16 - 0 = 16`. -/
private theorem decompose_wrap : decompose 4 (16 : ZMod 17) = (0, -1) := by
  obtain ⟨-, hparts, -, -, -, -, -, -⟩ := spec_17_4
  obtain ⟨hi, lo, hx, hlo, hdecomp⟩ := hparts (16 : ZMod 17)
  have hval : (16 : ZMod 17).val = 16 := by decide
  simp only [hval] at hx hdecomp
  obtain ⟨hl, hu⟩ := hlo
  have hpair : hi = 4 ∧ lo = 0 := by omega
  have hcond : ((16 : ℕ) : ℤ) - lo = (17 : ℤ) - 1 := by omega
  have hsub : lo - 1 = (-1 : ℤ) := by omega
  rw [ite_eq_left hcond] at hdecomp
  rw [hdecomp, hsub]

/-- Decompose reaching the corrected low endpoint: `15 = 4 * 4 + (-1)` wraps to `(0, -2)`. -/
private theorem decompose_15_wrap : decompose 4 (15 : ZMod 17) = (0, -2) := by
  obtain ⟨-, hparts, -, -, -, -, -, -⟩ := spec_17_4
  obtain ⟨hi, lo, hx, hlo, hdecomp⟩ := hparts (15 : ZMod 17)
  have hval : (15 : ZMod 17).val = 15 := by decide
  simp only [hval] at hx hdecomp
  obtain ⟨hl, hu⟩ := hlo
  have hpair : hi = 4 ∧ lo = -1 := by omega
  have hcond : ((15 : ℕ) : ℤ) - lo = (17 : ℤ) - 1 := by omega
  have hsub : lo - 1 = (-2 : ℤ) := by omega
  rw [ite_eq_left hcond] at hdecomp
  rw [hdecomp, hsub]

/-- Decompose on the centered tie: `6 = 1 * 4 + 2` with `2 = γ₂`. -/
private theorem decompose_tie : decompose 4 (6 : ZMod 17) = (1, 2) := by
  obtain ⟨-, hparts, -, -, -, -, -, -⟩ := spec_17_4
  obtain ⟨hi, lo, hx, hlo, hdecomp⟩ := hparts (6 : ZMod 17)
  have hval : (6 : ZMod 17).val = 6 := by decide
  simp only [hval] at hx hdecomp
  obtain ⟨hl, hu⟩ := hlo
  have hpair : hi = 1 ∧ lo = 2 := by omega
  have hcond : ((6 : ℕ) : ℤ) - lo ≠ (17 : ℤ) - 1 := by omega
  rw [ite_eq_right hcond] at hdecomp
  rw [hdecomp, hpair.1, hpair.2]

/-- The quotient bound at `q = 17`, `α = 4`, from the joint spec. -/
private theorem div_bound : 2 ≤ (17 - 1) / 4 := spec_17_4.2.2.1

/-- Output bounds for `r = 5` at `q = 17`, `α = 4`, from the joint spec. -/
private theorem decompose_5_bounds :
    0 ≤ (decompose 4 (5 : ZMod 17)).1 ∧
      (decompose 4 (5 : ZMod 17)).1 < ((17 : ℤ) - 1) / 4 ∧
      (-2 : ℤ) ≤ (decompose 4 (5 : ZMod 17)).2 ∧
      (decompose 4 (5 : ZMod 17)).2 ≤ 2 := by
  obtain ⟨⟨h0, h1⟩, hmem, -⟩ := spec_17_4.2.2.2.1 (5 : ZMod 17)
  obtain ⟨hl, hu⟩ := hmem
  exact ⟨h0, h1, hl, hu⟩

/-- Reconstruction for `r = 5` says `1 * 4 + 1` reduces to `5` modulo `17`. -/
private theorem decompose_5_recon :
    (((1 : ℤ) * 4 + 1 : ℤ) : ZMod 17) = (5 : ZMod 17) := by
  have h := (spec_17_4.2.2.2.1 (5 : ZMod 17)).2.2
  rw [decompose_normal] at h
  exact h

/-- Reconstruction for `r = 16` holds only modulo `17`: `0 * 4 + (-1)` reduces to `16`. -/
private theorem decompose_16_recon :
    (((0 : ℤ) * 4 + (-1) : ℤ) : ZMod 17) = (16 : ZMod 17) := by
  have h := (spec_17_4.2.2.2.1 (16 : ZMod 17)).2.2
  rw [decompose_wrap] at h
  exact h

/-- Output bounds for `r = 15` at `q = 17`, `α = 4`, tight at the low endpoint `-γ₂`. -/
private theorem decompose_15_bounds :
    0 ≤ (decompose 4 (15 : ZMod 17)).1 ∧
      (decompose 4 (15 : ZMod 17)).1 < ((17 : ℤ) - 1) / 4 ∧
      (-2 : ℤ) ≤ (decompose 4 (15 : ZMod 17)).2 ∧
      (decompose 4 (15 : ZMod 17)).2 ≤ 2 ∧
      (decompose 4 (15 : ZMod 17)).2 = (-2 : ℤ) := by
  obtain ⟨⟨h0, h1⟩, hmem, -⟩ := spec_17_4.2.2.2.1 (15 : ZMod 17)
  obtain ⟨hl, hu⟩ := hmem
  refine ⟨h0, h1, hl, hu, ?_⟩
  rw [decompose_15_wrap]

/-- Reconstruction for `r = 15` says `0 * 4 + (-2)` reduces to `15` modulo `17`. -/
private theorem decompose_15_recon :
    (((0 : ℤ) * 4 + (-2) : ℤ) : ZMod 17) = (15 : ZMod 17) := by
  have h := (spec_17_4.2.2.2.1 (15 : ZMod 17)).2.2
  rw [decompose_15_wrap] at h
  exact h

/-- `X` is its own remainder modulo `X ^ 256 + 1` over `ZMod 17`. -/
private theorem mod_X_self : (X : (ZMod 17)[X]) %ₘ (X ^ 256 + 1) = X := by
  have hmonic : ((X ^ 256 + 1 : (ZMod 17)[X])).Monic := by
    rw [← C_1]
    exact monic_X_pow_add_C (1 : ZMod 17) (by decide)
  have hdeg : ((X ^ 256 + 1 : (ZMod 17)[X])).degree = 256 := by
    rw [← C_1]
    exact Polynomial.degree_X_pow_add_C (by decide) (1 : ZMod 17)
  have hlt : (1 : WithBot ℕ) < 256 := by decide
  rw [Polynomial.modByMonic_eq_self_iff hmonic, Polynomial.degree_X, hdeg]
  exact hlt

/-- Coefficient `1` of `X` over `ZMod 17`. -/
private theorem coeff_X_one : (X : (ZMod 17)[X]).coeff ((1 : Fin 256) : ℕ) = 1 := by
  simp

/-- Power2Round on the polynomial `X` at coefficient `1`. -/
private theorem coeffs_power2Round_X :
    power2RoundCoeffs 2 (AdjoinRoot.mk _ (X : (ZMod 17)[X])) 1 = (0, 1) := by
  obtain ⟨-, -, -, -, hcoeffs, -, -, -⟩ := spec_17_4
  have h := hcoeffs 2 (X : (ZMod 17)[X]) 1
  rw [mod_X_self, coeff_X_one, power2Round_one] at h
  exact h

/-- `C 5` is its own remainder modulo `X ^ 256 + 1` over `ZMod 17`. -/
private theorem mod_C5_self :
    (Polynomial.C 5 : (ZMod 17)[X]) %ₘ (X ^ 256 + 1) = Polynomial.C 5 := by
  have hmonic : ((X ^ 256 + 1 : (ZMod 17)[X])).Monic := by
    rw [← C_1]
    exact monic_X_pow_add_C (1 : ZMod 17) (by decide)
  have hdeg : ((X ^ 256 + 1 : (ZMod 17)[X])).degree = 256 := by
    rw [← C_1]
    exact Polynomial.degree_X_pow_add_C (by decide) (1 : ZMod 17)
  rw [Polynomial.modByMonic_eq_self_iff hmonic, hdeg]
  exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

/-- Coefficient `0` of `C 5` over `ZMod 17`. -/
private theorem coeff_C5_zero :
    (Polynomial.C 5 : (ZMod 17)[X]).coeff ((0 : Fin 256) : ℕ) = 5 := by
  simp

/-- Decompose on the polynomial `C 5` at coefficient `0`. -/
private theorem coeffs_decompose_C5 :
    decomposeCoeffs 4 (AdjoinRoot.mk _ (Polynomial.C 5 : (ZMod 17)[X])) 0 = (1, 1) := by
  obtain ⟨-, -, -, -, -, hdecomp, -, -⟩ := spec_17_4
  have h := hdecomp (Polynomial.C 5 : (ZMod 17)[X]) 0
  rw [mod_C5_self, coeff_C5_zero, decompose_normal] at h
  exact h

/-- A two-entry vector of representatives over `ZMod 17`. -/
private noncomputable def vec2 : Fin 2 → (ZMod 17)[X] :=
  fun i => if i = 0 then X else Polynomial.C 5

/-- First entry of `vec2`. -/
private theorem vec2_zero : vec2 0 = (X : (ZMod 17)[X]) := by
  simp [vec2]

/-- Second entry of `vec2`. -/
private theorem vec2_one : vec2 1 = (Polynomial.C 5 : (ZMod 17)[X]) := by
  simp [vec2]

/-- Power2Round on the vector `vec2` at entry `0`, coefficient `1`. -/
private theorem vector_power2Round :
    power2RoundVector 2 (fun t ↦ AdjoinRoot.mk _ (vec2 t)) 0 1 = (0, 1) := by
  obtain ⟨-, -, -, -, -, -, hvec, -⟩ := spec_17_4
  have h := hvec 2 2 vec2 0 1
  rw [vec2_zero, mod_X_self, coeff_X_one, power2Round_one] at h
  exact h

/-- Decompose on the vector `vec2` at entry `1`, coefficient `0`. -/
private theorem vector_decompose :
    decomposeVector 4 (fun t ↦ AdjoinRoot.mk _ (vec2 t)) 1 0 = (1, 1) := by
  obtain ⟨-, -, -, -, -, -, -, hvec⟩ := spec_17_4
  have h := hvec 2 vec2 1 0
  rw [vec2_one, mod_C5_self, coeff_C5_zero, decompose_normal] at h
  exact h

end CSLibExtTest.ComputerScience.Power2RoundDecompose
