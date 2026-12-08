/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.CliffordGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import MathlibExt.Quantum.PauliExpansion

/-!
# Unitaries determined up to phase by Pauli conjugation

This module proves `unitary_determined_up_to_phase`: unitary `2 ^ n × 2 ^ n`
matrices `U` and `V` with `U * P * Uᴴ = V * P * Vᴴ` for every Pauli operator
`P = X ^ a Z ^ b` satisfy `U = exp (i * θ) • V` for some real angle `θ`. The
proof shows `W = Vᴴ * U` commutes with every Pauli operator, hence with every
matrix by the Pauli expansion, so `W` is a scalar matrix of unit modulus. The
same conclusion is derived for Clifford operators from agreement on the
single-qubit generators `X j` and `Z j`, and the unitaries fixing every Pauli
group element by conjugation are characterized as exactly the scalar phases.

## References

* D. Gottesman, An introduction to quantum error correction and
fault-tolerant quantum computation, Proc. Sympos. Appl. Math. 68 (2010),
arXiv:0904.2557, Section 3.5.
* J. Preskill, Lecture Notes for Physics 229:
Quantum Information and Computation, Chapter 7 (1998), Section 7.2,
equation (7.12).
-/

@[expose] public section

open scoped Matrix
open Cslib.CodingTheory
open Cslib.CodingTheory.CSS Cslib.CodingTheory.Clifford
open scoped BigOperators
open MathlibExt.Quantum.PauliXZ MathlibExt.Quantum.PauliExpansion

namespace MathlibExt.QuantumInformation.PauliConjugationWanted

set_option autoImplicit false

local notation "MQ" n => Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
local notation "UQ" n => Matrix.unitaryGroup (Fin n → ZMod 2) ℂ

/-- Both unitarity equations for a unitary-group element, with `star` unfolded to `ᴴ`. -/
private theorem unitary_mul_conjTranspose (n : ℕ) (U : UQ n) :
    (U : MQ n) * (U : MQ n)ᴴ = 1 ∧ (U : MQ n)ᴴ * (U : MQ n) = 1 := by
  have h1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have h2 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.star_eq_conjTranspose] at h1 h2
  exact ⟨h1, h2⟩

/-- Conjugation by a matrix with `Uᴴ * U = 1` distributes over matrix products. -/
private theorem conj_mul (n : ℕ) (U P Q : MQ n) (hU : Uᴴ * U = 1) :
    U * (P * Q) * Uᴴ = (U * P * Uᴴ) * (U * Q * Uᴴ) := by
  simp only [mul_assoc]
  rw [← mul_assoc Uᴴ U (Q * Uᴴ), hU, one_mul]

/-- If `U` and `V` conjugate a Pauli operator to the same image, then `Vᴴ * U`
commutes with that Pauli operator. -/
private theorem comm_of_conj_eq (n : ℕ) (U V : UQ n)
    (hPauli : ∀ a b : Fin n → ZMod 2,
      (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
        (V : MQ n) * pauli a b * (V : MQ n)ᴴ)
    (a b : Fin n → ZMod 2) :
    ((V : MQ n)ᴴ * (U : MQ n)) * pauli a b =
      pauli a b * ((V : MQ n)ᴴ * (U : MQ n)) := by
  have hU := (unitary_mul_conjTranspose n U).2
  have hV := (unitary_mul_conjTranspose n V).2
  have h2 := congrArg (fun M : MQ n => (V : MQ n)ᴴ * M * (U : MQ n)) (hPauli a b)
  simp only [mul_assoc] at h2
  rw [hU, mul_one] at h2
  rw [← mul_assoc (V : MQ n)ᴴ (V : MQ n), hV, one_mul] at h2
  rw [mul_assoc]
  exact h2

/-- A matrix commuting with every `X ^ a Z ^ b` also commutes with every Hermitian
Pauli string, which is a scalar multiple of `X ^ a Z ^ b`. -/
private theorem comm_hermPauli (n : ℕ) (W : MQ n)
    (hW : ∀ a b : Fin n → ZMod 2, W * pauli a b = pauli a b * W)
    (a b : Fin n → ZMod 2) :
    W * hermPauli a b = hermPauli a b * W := by
  have hP := hW a b
  rw [StabilizerCode.pauli_eq_pauliXZ] at hP
  simp only [hermPauli]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hP]

/-- A matrix commuting with every Hermitian Pauli string commutes with every matrix,
by linearity from the Pauli expansion. -/
private theorem comm_all_of_comm_hermPauli (n : ℕ) (W : MQ n)
    (hW : ∀ a b : Fin n → ZMod 2, W * hermPauli a b = hermPauli a b * W)
    (M : MQ n) : W * M = M * W := by
  conv_lhs => rw [← sum_pauliCoeff_smul_hermPauli M]
  conv_rhs => rw [← sum_pauliCoeff_smul_hermPauli M]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hW a b]

/-- A matrix commuting with every matrix is a scalar multiple of the identity. -/
private theorem scalar_of_comm_all (n : ℕ) (W : MQ n)
    (hW : ∀ M : MQ n, W * M = M * W) : ∃ d : ℂ, W = d • 1 := by
  have hcomm : ∀ i j : Fin n → ZMod 2, Commute (Matrix.single i j 1) W :=
    fun i j => (hW (Matrix.single i j 1)).symm
  have hmem := Matrix.mem_range_scalar_iff_commute_single'.mpr hcomm
  obtain ⟨d, hd⟩ := hmem
  refine ⟨d, ?_⟩
  rw [← hd]
  ext i j
  by_cases hij : i = j
  · simp [Matrix.scalar_apply, Matrix.smul_apply, smul_eq_mul, hij]
  · simp [Matrix.scalar_apply, Matrix.smul_apply, smul_eq_mul, hij]

/-- A complex number with `star d * d = 1` is `exp (I * θ)` for a real `θ`, via the
norm-one polar form. -/
private theorem phase_of_unit_scalar (d : ℂ) (h : star d * d = 1) :
    ∃ θ : ℝ, d = Complex.exp (Complex.I * (θ : ℂ)) := by
  have hnorm : ‖d‖ * ‖d‖ = 1 := by
    have h2 := congrArg norm h
    simpa [norm_mul, norm_star] using h2
  have hnn : 0 ≤ ‖d‖ := norm_nonneg _
  have h1 : ‖d‖ = 1 := by nlinarith [sq_nonneg (‖d‖ - 1), hnorm, hnn]
  refine ⟨Complex.arg d, ?_⟩
  have hpolar := Complex.norm_mul_exp_arg_mul_I d
  rw [h1, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at hpolar
  exact hpolar.symm

/-- The identity Pauli operator: `X ^ 0 Z ^ 0 = 1`. -/
private theorem pauliXZ_zero_zero (n : ℕ) :
    pauliXZ (0 : Fin n → ZMod 2) (0 : Fin n → ZMod 2) = 1 := by
  ext u v
  rw [pauliXZ_apply, add_zero]
  by_cases huv : u = v
  · subst huv
    have hv0 : (0 : ZMod 2).val = 0 := by decide
    simp [zero_dotProduct, hv0]
  · simp [huv]

/-- An `X`-type Pauli operator over a sum splits into a product of `X`-type factors. -/
private theorem pauliXZ_add_X (n : ℕ) (X S : Fin n → ZMod 2) :
    pauliXZ (X + S) 0 = pauliXZ X 0 * pauliXZ S 0 := by
  have hmul := pauliXZ_mul X 0 S 0
  rw [zero_dotProduct] at hmul
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  rw [hv0, pow_zero, one_smul, add_zero] at hmul
  exact hmul.symm

/-- A `Z`-type Pauli operator over a sum splits into a product of `Z`-type factors. -/
private theorem pauliXZ_add_Z (n : ℕ) (X S : Fin n → ZMod 2) :
    pauliXZ 0 (X + S) = pauliXZ 0 X * pauliXZ 0 S := by
  have hmul := pauliXZ_mul 0 X 0 S
  rw [dotProduct_zero] at hmul
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  rw [hv0, pow_zero, one_smul, add_zero] at hmul
  exact hmul.symm

/-- Every Pauli operator splits as an `X`-type times a `Z`-type Pauli operator. -/
private theorem pauliXZ_split (n : ℕ) (a b : Fin n → ZMod 2) :
    pauliXZ a b = pauliXZ a 0 * pauliXZ 0 b := by
  have hmul := pauliXZ_mul a 0 0 b
  rw [zero_dotProduct] at hmul
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  rw [hv0, pow_zero, one_smul, add_zero, zero_add] at hmul
  exact hmul.symm

/-- Agreement on the single-qubit generators `X j`, `Z j` extends to every `X ^ a Z ^ b`:
each factor is a generator or the identity, products inherit agreement, and every Pauli
operator is a product of its single-qubit factors. -/
private theorem conj_eq_of_generator_eq (n : ℕ) (U V : UQ n)
    (hGen : ∀ j : Fin n,
      (U : MQ n) * pauli (Pi.single j 1) 0 * (U : MQ n)ᴴ =
        (V : MQ n) * pauli (Pi.single j 1) 0 * (V : MQ n)ᴴ ∧
      (U : MQ n) * pauli 0 (Pi.single j 1) * (U : MQ n)ᴴ =
        (V : MQ n) * pauli 0 (Pi.single j 1) * (V : MQ n)ᴴ)
    (a b : Fin n → ZMod 2) :
    (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
      (V : MQ n) * pauli a b * (V : MQ n)ᴴ := by
  have hU1 := (unitary_mul_conjTranspose n U).1
  have hV1 := (unitary_mul_conjTranspose n V).1
  have hU2 := (unitary_mul_conjTranspose n U).2
  have hV2 := (unitary_mul_conjTranspose n V).2
  have hfacX : ∀ j : Fin n,
      (U : MQ n) * pauliXZ (Pi.single j (a j)) 0 * (U : MQ n)ᴴ =
        (V : MQ n) * pauliXZ (Pi.single j (a j)) 0 * (V : MQ n)ᴴ := by
    intro j
    have hj : a j = 0 ∨ a j = 1 := by
      have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact h2 (a j)
    rcases hj with hj0 | hj1
    · rw [hj0, Pi.single_zero, pauliXZ_zero_zero, mul_one, mul_one, hU1, hV1]
    · rw [hj1, ← StabilizerCode.pauli_eq_pauliXZ]
      exact (hGen j).1
  have hfacZ : ∀ j : Fin n,
      (U : MQ n) * pauliXZ 0 (Pi.single j (b j)) * (U : MQ n)ᴴ =
        (V : MQ n) * pauliXZ 0 (Pi.single j (b j)) * (V : MQ n)ᴴ := by
    intro j
    have hj : b j = 0 ∨ b j = 1 := by
      have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact h2 (b j)
    rcases hj with hj0 | hj1
    · rw [hj0, Pi.single_zero, pauliXZ_zero_zero, mul_one, mul_one, hU1, hV1]
    · rw [hj1, ← StabilizerCode.pauli_eq_pauliXZ]
      exact (hGen j).2
  have hsumX : ∀ s : Finset (Fin n),
      (U : MQ n) * pauliXZ (∑ j ∈ s, Pi.single j (a j)) 0 * (U : MQ n)ᴴ =
        (V : MQ n) * pauliXZ (∑ j ∈ s, Pi.single j (a j)) 0 * (V : MQ n)ᴴ := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [pauliXZ_zero_zero, mul_one, mul_one, hU1, hV1]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, pauliXZ_add_X, conj_mul n _ _ _ hU2,
        conj_mul n _ _ _ hV2, hfacX j, ih]
  have hsumZ : ∀ s : Finset (Fin n),
      (U : MQ n) * pauliXZ 0 (∑ j ∈ s, Pi.single j (b j)) * (U : MQ n)ᴴ =
        (V : MQ n) * pauliXZ 0 (∑ j ∈ s, Pi.single j (b j)) * (V : MQ n)ᴴ := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [pauliXZ_zero_zero, mul_one, mul_one, hU1, hV1]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, pauliXZ_add_Z, conj_mul n _ _ _ hU2,
        conj_mul n _ _ _ hV2, hfacZ j, ih]
  have hdecompX : (∑ j ∈ Finset.univ, Pi.single j (a j)) = a := by
    funext i
    simp only [Finset.sum_apply]
    exact Fintype.sum_pi_single i a
  have hdecompZ : (∑ j ∈ Finset.univ, Pi.single j (b j)) = b := by
    funext i
    simp only [Finset.sum_apply]
    exact Fintype.sum_pi_single i b
  have hX := hsumX Finset.univ
  rw [hdecompX] at hX
  have hZ := hsumZ Finset.univ
  rw [hdecompZ] at hZ
  have hsplit := pauliXZ_split n a b
  rw [StabilizerCode.pauli_eq_pauliXZ, hsplit, conj_mul n _ _ _ hU2, conj_mul n _ _ _ hV2,
    hX, hZ]

/-- Two unitaries with the same conjugation action on every Pauli operator differ by a
global phase: `W = Vᴴ * U` commutes with every Pauli operator, hence with every matrix,
so `W` is a unit-modulus scalar. -/
private theorem unitary_eq_of_pauli_conj_eq (n : ℕ) (U V : UQ n)
    (hPauli : ∀ a b : Fin n → ZMod 2,
      (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
        (V : MQ n) * pauli a b * (V : MQ n)ᴴ) :
    ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n) := by
  set W : MQ n := (V : MQ n)ᴴ * (U : MQ n) with hWdef
  have hWcomm : ∀ a b : Fin n → ZMod 2, W * pauli a b = pauli a b * W :=
    fun a b => comm_of_conj_eq n U V hPauli a b
  have hWherm : ∀ a b : Fin n → ZMod 2, W * hermPauli a b = hermPauli a b * W :=
    fun a b => comm_hermPauli n W hWcomm a b
  have hWall : ∀ M : MQ n, W * M = M * W :=
    fun M => comm_all_of_comm_hermPauli n W hWherm M
  obtain ⟨d, hd⟩ := scalar_of_comm_all n W hWall
  have hU := unitary_mul_conjTranspose n U
  have hV := unitary_mul_conjTranspose n V
  have hWunit : Wᴴ * W = 1 := by
    rw [hWdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [mul_assoc]
    rw [← mul_assoc (V : MQ n) (V : MQ n)ᴴ (U : MQ n), hV.1, one_mul, hU.2]
  have hscalar : star d * d = 1 := by
    have h2 : (d • (1 : MQ n))ᴴ * (d • (1 : MQ n)) = 1 := by
      rw [← hd]
      exact hWunit
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at h2
    have h3 : (star d • (1 : MQ n)) * (d • (1 : MQ n)) = (star d * d) • (1 : MQ n) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
    rw [h3] at h2
    have h4 := congrArg (fun M : MQ n => M 0 0) h2
    simpa [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] using h4
  obtain ⟨θ, hθ⟩ := phase_of_unit_scalar d hscalar
  refine ⟨θ, ?_⟩
  have hUW : (U : MQ n) = (V : MQ n) * W := by
    rw [hWdef, ← mul_assoc, hV.1, one_mul]
  rw [hUW, hd, hθ, Algebra.mul_smul_comm, mul_one]

/-- A unitary is determined up to global phase by its conjugation action on
all Pauli operators `X^a Z^b`. For Clifford operators, the images of the
single-qubit generators `X_j` and `Z_j` suffice. The unitaries fixing every
Pauli group element by conjugation are exactly the scalar phases.

Conjugated images are equal as matrices, and the global phase is
`exp (i θ)` for an arbitrary real angle. The computational basis is indexed
by binary strings, including the unique empty string when `n = 0`.

Sources: D. Gottesman, An introduction to quantum error correction and
fault-tolerant quantum computation, Proc. Sympos. Appl. Math. 68 (2010),
arXiv:0904.2557, Section 3.5; J. Preskill, Lecture Notes for Physics 229:
Quantum Information and Computation, Chapter 7 (1998), Section 7.2,
equation (7.12). -/
public theorem unitary_determined_up_to_phase (n : ℕ) :
    (∀ (U V : UQ n)
      (hPauli : ∀ a b : Fin n → ZMod 2,
        (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
          (V : MQ n) * pauli a b * (V : MQ n)ᴴ),
      ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n)) ∧
    (∀ (U V : UQ n) (hU : U ∈ cliffordGroup n) (hV : V ∈ cliffordGroup n)
      (hGenerators : ∀ j : Fin n,
        (U : MQ n) * pauli (Pi.single j 1) 0 * (U : MQ n)ᴴ =
          (V : MQ n) * pauli (Pi.single j 1) 0 * (V : MQ n)ᴴ ∧
        (U : MQ n) * pauli 0 (Pi.single j 1) * (U : MQ n)ᴴ =
          (V : MQ n) * pauli 0 (Pi.single j 1) * (V : MQ n)ᴴ),
      ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n)) ∧
    (∀ U : UQ n,
      (∀ P : PauliGroup n, (U : MQ n) * P.toMatrix * (U : MQ n)ᴴ = P.toMatrix) ↔
        ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (1 : MQ n))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V hPauli
    exact unitary_eq_of_pauli_conj_eq n U V hPauli
  · intro U V _hU _hV hGenerators
    have hPauli : ∀ a b : Fin n → ZMod 2,
        (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
          (V : MQ n) * pauli a b * (V : MQ n)ᴴ :=
      fun a b => conj_eq_of_generator_eq n U V hGenerators a b
    exact unitary_eq_of_pauli_conj_eq n U V hPauli
  · intro U
    constructor
    · intro hfix
      have hPM : ∀ a b : Fin n → ZMod 2,
          pauli a b = (⟨0, a, b⟩ : PauliGroup n).toMatrix := by
        intro a b
        have hdef : (⟨0, a, b⟩ : PauliGroup n).toMatrix
            = Complex.I ^ (0 : ZMod 4).val • pauli a b := rfl
        rw [hdef]
        have hv0 : (0 : ZMod 4).val = 0 := by decide
        rw [hv0, pow_zero, one_smul]
      have hPauli : ∀ a b : Fin n → ZMod 2,
          (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
            ((1 : UQ n) : MQ n) * pauli a b * (((1 : UQ n) : MQ n))ᴴ := by
        intro a b
        have hP := hfix ⟨0, a, b⟩
        rw [hPM a b, hP, ← hPM a b, Submonoid.coe_one, Matrix.conjTranspose_one, one_mul,
          mul_one]
      obtain ⟨θ, hθ⟩ := unitary_eq_of_pauli_conj_eq n U 1 hPauli
      rw [Submonoid.coe_one] at hθ
      exact ⟨θ, hθ⟩
    · rintro ⟨θ, hθ⟩
      intro P
      have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 :=
        Complex.norm_exp_I_mul_ofReal θ
      have hmul := RCLike.mul_conj (Complex.exp (Complex.I * (θ : ℂ)))
      rw [hnorm] at hmul
      norm_num at hmul
      have hc1 : Complex.exp (Complex.I * (θ : ℂ)) *
          star (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
        simp only [RCLike.star_def]
        exact hmul
      have hsmul : ∀ M : MQ n,
          (Complex.exp (Complex.I * (θ : ℂ)) • 1) * M *
            (star (Complex.exp (Complex.I * (θ : ℂ))) • 1) = M := by
        intro M
        have e : (Complex.exp (Complex.I * (θ : ℂ)) • 1) * M *
            (star (Complex.exp (Complex.I * (θ : ℂ))) • 1)
            = (star (Complex.exp (Complex.I * (θ : ℂ))) *
              Complex.exp (Complex.I * (θ : ℂ))) • M := by
          rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul, smul_smul]
        rw [e]
        have hc1' : star (Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
          rw [mul_comm]
          exact hc1
        rw [hc1', one_smul]
      rw [hθ, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      exact hsmul P.toMatrix

end MathlibExt.QuantumInformation.PauliConjugationWanted
