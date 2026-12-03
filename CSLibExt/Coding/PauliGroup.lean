/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.StabilizerCode
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The Pauli group, its binary representation, and stabilizer tableaux

Basis states of `n` qubits are indexed by `F₂ⁿ = Fin n → ZMod 2`, and
`Cslib.CodingTheory.CSS.pauli x z` is the operator `X^x Z^z`, which sends `|v⟩` to
`(-1)^(z · v) |v + x⟩`. Every element of the `n`-qubit Pauli group is `i^k X^x Z^z` for exactly
one `(k, x, z) ∈ ZMod 4 × F₂ⁿ × F₂ⁿ`; on one qubit, `Y = i X Z` is `(1, 1, 1)`.

* `PauliGroup n` records an element by these coordinates. Its product is
  `(i^k X^x Z^z) (i^k' X^x' Z^z') = i^(k + k' + 2 (z · x')) X^(x + x') Z^(z + z')`, and
  `PauliGroup.toMatrix` is an injective multiplicative map into the unitary group. The group has
  `4 ^ (n + 1)` elements; each squares to `1` or `-1` and is Hermitian exactly when it squares
  to `1`.
* Forgetting the phase sends products to sums of the binary vectors `(x, z) ∈ F₂ⁿ × F₂ⁿ`
  (`PauliGroup.vec_mul`). Two elements commute exactly when the symplectic form
  `ω((x, z), (x', z')) = x · z' + x' · z` of their binary vectors vanishes
  (`PauliGroup.commute_iff`; `PauliGroup.commute_toMatrix_iff` for their matrices), and
  anticommute otherwise (`PauliGroup.toMatrix_mul_toMatrix`). The form is bilinear, alternating
  and nondegenerate.
* A `StabilizerTableau n` has `n` rows in `PauliGroup n`. Its semantics
  `StabilizerTableau.stateSpace` is the joint `+1` eigenspace of the rows, which is the code
  space `Cslib.CodingTheory.StabilizerCode.codeSpace` of the same generators. If the rows square
  to `1`, have pairwise vanishing symplectic form, and have linearly independent binary vectors,
  the eigenspace is a line; de Wolf calls its unit vectors (equal up to a global phase) the
  stabilizer state of the tableau. The basis state `|x⟩` has the rows `(-1)^(x_j) Z_j`; for
  `x = 0` they are `Z_0, …, Z_{n-1}` (rows and qubits are indexed from `0`).

Rows carry the fourth-root phases `i ^ k` of the Pauli group; for a row that squares to `1` the
phase is `±1` when `x · z = 0` and `±i` when `x · z = 1`.

## Sources

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Chapter 20, Section 20.1:
  the Pauli group `{±1, ±i} · {I, X, Y, Z}^⊗n` with `4 ^ (n + 1)` elements and `Y = i X Z`; a
  state determined by `n` independent stabilizing Pauli elements is a stabilizer state, and every
  basis state is one (`|0⟩` is stabilized by `Z`, `|1⟩` by `-Z`).
* D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute
  of Technology (1997), arXiv:quant-ph/9705052. Section 3.2: the space fixed by an abelian
  stabilizer containing neither `i` nor `-1`; every Pauli element squares to `±1`, is unitary,
  and is Hermitian or anti-Hermitian, and any two commute or anticommute. Section 3.4: in the binary
  representation products become sums, and two elements commute exactly when the form of
  equation (3.23) vanishes.
-/

@[expose] public section

open scoped Matrix

namespace Cslib.CodingTheory

open Cslib.CodingTheory.CSS

/-- **The `n`-qubit Pauli group in binary coordinates.** The element `⟨k, x, z⟩` stands for the
operator `i ^ k X^x Z^z` (`PauliGroup.toMatrix`): phase flips `Z` on the qubits where `z` is `1`,
then bit flips `X` on the qubits where `x` is `1`, times the scalar `i ^ k`. -/
@[ext]
structure PauliGroup (n : ℕ) where
  /-- The phase exponent `k`: the element carries the scalar `i ^ k`. -/
  phase : ZMod 4
  /-- The bit-flip part: `X` acts on the qubits where `x` is `1`. -/
  x : Fin n → ZMod 2
  /-- The phase-flip part: `Z` acts on the qubits where `z` is `1`. -/
  z : Fin n → ZMod 2
  deriving DecidableEq

namespace PauliGroup

/-- **Identity.** The element `⟨0, 0, 0⟩`, the operator `I`. -/
instance {n : ℕ} : One (PauliGroup n) :=
  ⟨⟨0, 0, 0⟩⟩

/-- **Product.** `⟨k, x, z⟩ * ⟨k', x', z'⟩ = ⟨k + k' + 2 (z · x'), x + x', z + z'⟩`: moving `Z^z`
past `X^x'` costs the sign `(-1)^(z · x')`, so the bit `z · x'` enters the phase as
`2 * (z · x').val` in `ZMod 4`. -/
instance {n : ℕ} : Mul (PauliGroup n) :=
  ⟨fun P Q => ⟨P.phase + Q.phase + 2 * ((P.z ⬝ᵥ Q.x).val : ZMod 4), P.x + Q.x, P.z + Q.z⟩⟩

/-- **Inverse.** `⟨k, x, z⟩⁻¹ = ⟨-k + 2 (x · z), x, z⟩`, since `Z^z X^x = (-1)^(x · z) X^x Z^z`. -/
instance {n : ℕ} : Inv (PauliGroup n) :=
  ⟨fun P => ⟨-P.phase + 2 * ((P.x ⬝ᵥ P.z).val : ZMod 4), P.x, P.z⟩⟩

private theorem mul_phase {n : ℕ} (P Q : PauliGroup n) :
    (P * Q).phase = P.phase + Q.phase + 2 * ((P.z ⬝ᵥ Q.x).val : ZMod 4) := rfl

private theorem mul_x {n : ℕ} (P Q : PauliGroup n) : (P * Q).x = P.x + Q.x := rfl

private theorem mul_z {n : ℕ} (P Q : PauliGroup n) : (P * Q).z = P.z + Q.z := rfl

private theorem inv_phase {n : ℕ} (P : PauliGroup n) :
    P⁻¹.phase = -P.phase + 2 * ((P.x ⬝ᵥ P.z).val : ZMod 4) := rfl

private theorem inv_x {n : ℕ} (P : PauliGroup n) : P⁻¹.x = P.x := rfl

private theorem inv_z {n : ℕ} (P : PauliGroup n) : P⁻¹.z = P.z := rfl

private theorem one_phase {n : ℕ} : (1 : PauliGroup n).phase = 0 := rfl

private theorem one_x {n : ℕ} : (1 : PauliGroup n).x = 0 := rfl

private theorem one_z {n : ℕ} : (1 : PauliGroup n).z = 0 := rfl

private theorem two_val_add : ∀ a b : ZMod 2,
    2 * ((a + b).val : ZMod 4) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4) := by
  decide

/-- The product of `PauliGroup n` is associative. -/
protected theorem mul_assoc {n : ℕ} (P Q R : PauliGroup n) : P * Q * R = P * (Q * R) := by
  refine PauliGroup.ext ?_ ?_ ?_
  · simp only [mul_phase, mul_x, mul_z]
    rw [add_dotProduct, dotProduct_add, two_val_add, two_val_add]
    ring
  · simp only [mul_x]
    exact add_assoc _ _ _
  · simp only [mul_z]
    exact add_assoc _ _ _

/-- The identity `⟨0, 0, 0⟩` is a left identity for the product. -/
protected theorem one_mul {n : ℕ} (P : PauliGroup n) : 1 * P = P := by
  refine PauliGroup.ext ?_ ?_ ?_
  · simp only [mul_phase, one_phase, one_z, zero_dotProduct, ZMod.val_zero]
    ring
  · simp only [mul_x, one_x, zero_add]
  · simp only [mul_z, one_z, zero_add]

/-- The inverse `⟨-k + 2 (x · z), x, z⟩` is a left inverse of `⟨k, x, z⟩`. -/
protected theorem inv_mul_cancel {n : ℕ} (P : PauliGroup n) : P⁻¹ * P = 1 := by
  refine PauliGroup.ext ?_ ?_ ?_
  · simp only [mul_phase, inv_phase, inv_z, one_phase]
    rw [dotProduct_comm P.z P.x]
    have hdec : ∀ k : ZMod 4, ∀ a : ZMod 2,
        -k + 2 * (a.val : ZMod 4) + k + 2 * (a.val : ZMod 4) = 0 := by
      decide
    exact hdec _ _
  · simp only [mul_x, inv_x, one_x, CSS.add_self_eq_zero]
  · simp only [mul_z, inv_z, one_z, CSS.add_self_eq_zero]

/-- **The Pauli group law.** The product, identity and inverse above, assembled by
`Group.ofLeftAxioms` from `PauliGroup.mul_assoc`, `PauliGroup.one_mul` and
`PauliGroup.inv_mul_cancel`. -/
instance {n : ℕ} : Group (PauliGroup n) :=
  Group.ofLeftAxioms PauliGroup.mul_assoc PauliGroup.one_mul PauliGroup.inv_mul_cancel

/-- **Finiteness.** `PauliGroup n` is in bijection with `ZMod 4 × F₂ⁿ × F₂ⁿ`. -/
instance {n : ℕ} : Fintype (PauliGroup n) :=
  Fintype.ofEquiv (ZMod 4 × (Fin n → ZMod 2) × (Fin n → ZMod 2))
    ⟨fun t => ⟨t.1, t.2.1, t.2.2⟩, fun P => (P.phase, P.x, P.z), fun _ => rfl, fun _ => rfl⟩

/-- **Order of the Pauli group.** With the `Fintype` instance above, `PauliGroup n` has
`4 ^ (n + 1)` elements. -/
theorem card_eq_four_pow {n : ℕ} : Fintype.card (PauliGroup n) = 4 ^ (n + 1) := by
  have hcard : Fintype.card (PauliGroup n)
      = Fintype.card (ZMod 4 × (Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    Fintype.card_congr ⟨fun P => (P.phase, P.x, P.z), fun t => ⟨t.1, t.2.1, t.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [hcard]
  simp only [Fintype.card_prod, ZMod.card]
  have hfn : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_pi_const, ZMod.card]
  rw [hfn]
  have h4 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_add, two_mul]
  rw [pow_succ', h4]

/-- **Matrix of an element.** `toMatrix ⟨k, x, z⟩ = i ^ k • X^x Z^z`, where `X^x Z^z` is
`Cslib.CodingTheory.CSS.pauli x z`, sending `|v⟩` to `(-1)^(z · v) |v + x⟩`, and `i ^ k` is
`Complex.I ^ k.val`. -/
noncomputable def toMatrix {n : ℕ} (P : PauliGroup n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Complex.I ^ P.phase.val • pauli P.x P.z

private theorem pauli_zero_zero {n : ℕ} :
    CSS.pauli (0 : Fin n → ZMod 2) 0 = 1 := by
  ext u v
  simp only [CSS.pauli, Matrix.of_apply, Matrix.one_apply, add_zero]
  by_cases huv : u = v
  · rw [ite_eq_left huv, ite_eq_left huv, zero_dotProduct, CSS.sign_zero]
  · rw [ite_eq_right huv, ite_eq_right huv]

/-- `toMatrix` sends the identity `⟨0, 0, 0⟩` to the identity matrix. -/
theorem toMatrix_one {n : ℕ} : toMatrix (1 : PauliGroup n) = 1 := by
  have v0 : (0 : ZMod 4).val = 0 := by decide
  have h1 : toMatrix (1 : PauliGroup n)
      = Complex.I ^ (0 : ZMod 4).val • CSS.pauli 0 0 := rfl
  rw [h1, v0, pauli_zero_zero, pow_zero, one_smul]

private theorem I_pow_mod_four (m : ℕ) :
    Complex.I ^ (m % 4) = Complex.I ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private theorem I_pow_val_add {k k' : ZMod 4} :
    Complex.I ^ (k + k').val = Complex.I ^ k.val * Complex.I ^ k'.val := by
  rw [ZMod.val_add, I_pow_mod_four, pow_add]

private theorem I_pow_two_val {b : ZMod 2} :
    Complex.I ^ (2 * (b.val : ZMod 4)).val = (-1 : ℂ) ^ b.val := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have e0 : (2 * ((0 : ZMod 2).val : ZMod 4)).val = 0 := by decide
  have e1 : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
  have v0 : (0 : ZMod 2).val = 0 := by decide
  have v1 : (1 : ZMod 2).val = 1 := by decide
  rcases h2 b with rfl | rfl
  · rw [e0, v0]
    simp
  · rw [e1, v1, pow_two, Complex.I_mul_I, pow_one]

private theorem pauli_mul {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    CSS.pauli a b * CSS.pauli a' b'
      = CSS.sign (b ⬝ᵥ a') • CSS.pauli (a + a') (b + b') := by
  rw [StabilizerCode.pauli_eq_pauliXZ, StabilizerCode.pauli_eq_pauliXZ,
    StabilizerCode.pauli_eq_pauliXZ, MathlibExt.Quantum.PauliXZ.pauliXZ_mul]
  simp only [CSS.sign]

/-- **`toMatrix` is multiplicative.** `toMatrix (P * Q) = toMatrix P * toMatrix Q` for all
`P Q : PauliGroup n`. -/
theorem toMatrix_mul {n : ℕ} (P Q : PauliGroup n) :
    toMatrix (P * Q) = toMatrix P * toMatrix Q := by
  have hscalar : Complex.I ^ (P.phase + Q.phase + 2 * ((P.z ⬝ᵥ Q.x).val : ZMod 4)).val
      = (Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val) * (-1 : ℂ) ^ (P.z ⬝ᵥ Q.x).val := by
    rw [I_pow_val_add, I_pow_val_add, I_pow_two_val]
  simp only [toMatrix, mul_phase, mul_x, mul_z]
  rw [hscalar, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, pauli_mul, smul_smul, smul_smul]
  congr 1

private theorem toMatrix_apply {n : ℕ} (P : PauliGroup n) (u v : Fin n → ZMod 2) :
    toMatrix P u v
      = Complex.I ^ P.phase.val * (if u = v + P.x then CSS.sign (P.z ⬝ᵥ v) else 0) := by
  simp only [toMatrix, Matrix.smul_apply, CSS.pauli, Matrix.of_apply, smul_eq_mul]

private theorem sign_injective : Function.Injective CSS.sign := by
  intro a b h
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have s0 : CSS.sign 0 = 1 := CSS.sign_zero
  have s1 : CSS.sign 1 = -1 := CSS.sign_one
  revert h
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · intro _
    rfl
  · intro h
    rw [s0, s1] at h
    norm_num at h
  · intro h
    rw [s0, s1] at h
    norm_num at h
  · intro _
    rfl

private theorem I_pow_val_injective {k k' : ZMod 4}
    (h : Complex.I ^ k.val = Complex.I ^ k'.val) : k = k' := by
  have h4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have v0 : (0 : ZMod 4).val = 0 := by decide
  have v1 : (1 : ZMod 4).val = 1 := by decide
  have v2 : (2 : ZMod 4).val = 2 := by decide
  have v3 : (3 : ZMod 4).val = 3 := by decide
  have r0 : (Complex.I ^ 0).re = 1 := by simp
  have r1 : (Complex.I ^ 1).re = 0 := by simp
  have r2 : (Complex.I ^ 2).re = -1 := by simp [pow_two, Complex.I_mul_I]
  have r3 : (Complex.I ^ 3).re = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Complex.I_mul_I]
    simp
  have i1 : (Complex.I ^ 1).im = 1 := by simp
  have i3 : (Complex.I ^ 3).im = -1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Complex.I_mul_I]
    simp
  revert h
  rcases h4 k with rfl | rfl | rfl | rfl <;> rcases h4 k' with rfl | rfl | rfl | rfl <;>
    first
      | (intro _; rfl)
      | (intro h; replace h := congrArg Complex.im h; rw [v1, v3, i1, i3] at h; norm_num at h)
      | (intro h; replace h := congrArg Complex.re h; rw [v0, v1, r0, r1] at h; norm_num at h)
      | (intro h; replace h := congrArg Complex.re h; rw [v0, v2, r0, r2] at h; norm_num at h)
      | (intro h; replace h := congrArg Complex.re h; rw [v0, v3, r0, r3] at h; norm_num at h)
      | (intro h; replace h := congrArg Complex.re h; rw [v1, v2, r1, r2] at h; norm_num at h)
      | (intro h; replace h := congrArg Complex.re h; rw [v2, v3, r2, r3] at h; norm_num at h)

/-- **The representation is faithful.** `toMatrix` is injective, so each operator
`i ^ k X^x Z^z` determines `(k, x, z)`. -/
theorem toMatrix_injective {n : ℕ} : Function.Injective (toMatrix (n := n)) := by
  intro P Q h
  have hentry : ∀ u v : Fin n → ZMod 2, toMatrix P u v = toMatrix Q u v := by
    intro u v
    rw [h]
  have hPx : P.x = Q.x := by
    have h0 := hentry P.x 0
    rw [toMatrix_apply, toMatrix_apply] at h0
    have hc : P.x = 0 + P.x := (zero_add _).symm
    rw [ite_eq_left hc, zero_add, dotProduct_zero, dotProduct_zero, CSS.sign_zero, mul_one] at h0
    by_cases hxx : P.x = Q.x
    · exact hxx
    · rw [ite_eq_right hxx, mul_zero] at h0
      exact absurd h0 (pow_ne_zero _ Complex.I_ne_zero)
  have hPk : P.phase = Q.phase := by
    have h0 := hentry P.x 0
    rw [toMatrix_apply, toMatrix_apply] at h0
    have hc : P.x = 0 + P.x := (zero_add _).symm
    rw [ite_eq_left hc, zero_add, dotProduct_zero, dotProduct_zero, CSS.sign_zero, mul_one,
      ite_eq_left hPx, mul_one] at h0
    exact I_pow_val_injective h0
  have hPz : P.z = Q.z := by
    funext i
    have h1 := hentry (Pi.single i 1 + P.x) (Pi.single i 1)
    rw [toMatrix_apply, toMatrix_apply] at h1
    have hcP : Pi.single i 1 + P.x = Pi.single i 1 + P.x := rfl
    have hcQ : Pi.single i 1 + P.x = Pi.single i 1 + Q.x := by rw [hPx]
    rw [ite_eq_left hcP, ite_eq_left hcQ] at h1
    rw [← hPk] at h1
    have hne : Complex.I ^ P.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hs := mul_left_cancel₀ hne h1
    have hdot := sign_injective hs
    rw [dotProduct_single_one, dotProduct_single_one] at hdot
    exact hdot
  exact PauliGroup.ext hPk hPx hPz

private theorem swap_add_eq {n : ℕ} (u v a : Fin n → ZMod 2) :
    (v = u + a) ↔ (u = v + a) := by
  have haa : a + a = (0 : Fin n → ZMod 2) := CSS.add_self_eq_zero a
  constructor <;> intro h
  · calc u = u + 0 := (add_zero _).symm
      _ = u + (a + a) := by rw [haa]
      _ = (u + a) + a := by rw [← add_assoc]
      _ = v + a := by rw [h]
  · calc v = v + 0 := (add_zero _).symm
      _ = v + (a + a) := by rw [haa]
      _ = (v + a) + a := by rw [← add_assoc]
      _ = u + a := by rw [h]

private theorem conjTranspose_pauli {n : ℕ} (a b : Fin n → ZMod 2) :
    (CSS.pauli a b)ᴴ = CSS.sign (a ⬝ᵥ b) • CSS.pauli a b := by
  ext u v
  simp only [Matrix.conjTranspose_apply, CSS.pauli, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases huv : u = v + a
  · have huv' : v = u + a := (swap_add_eq _ _ _).mpr huv
    rw [ite_eq_left huv', ite_eq_left huv, huv, dotProduct_add, CSS.sign_add, star_mul,
      CSS.star_sign, CSS.star_sign, dotProduct_comm a b]
  · have huv' : ¬ v = u + a := fun h => huv ((swap_add_eq _ _ _).mp h)
    rw [ite_eq_right huv', ite_eq_right huv, star_zero, mul_zero]

private theorem star_I_pow_val {k : ZMod 4} :
    star (Complex.I ^ k.val) = Complex.I ^ (-k).val := by
  have h4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have v0 : (0 : ZMod 4).val = 0 := by decide
  have v1 : (1 : ZMod 4).val = 1 := by decide
  have v2 : (2 : ZMod 4).val = 2 := by decide
  have v3 : (3 : ZMod 4).val = 3 := by decide
  have n0 : (-0 : ZMod 4).val = 0 := by decide
  have n1 : (-1 : ZMod 4).val = 3 := by decide
  have n2 : (-2 : ZMod 4).val = 2 := by decide
  have n3 : (-3 : ZMod 4).val = 1 := by decide
  have hI3 : (Complex.I ^ 3 : ℂ) = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Complex.I_mul_I]
    ring
  rcases h4 k with rfl | rfl | rfl | rfl
  · rw [v0, n0]
    simp
  · rw [v1, n1, hI3]
    simp
  · rw [v2, n2]
    simp [pow_two, Complex.I_mul_I]
  · rw [v3, n3, hI3]
    simp

/-- **Adjoint.** `(toMatrix P)ᴴ = toMatrix P⁻¹` for every `P : PauliGroup n`. -/
theorem conjTranspose_toMatrix {n : ℕ} (P : PauliGroup n) : (toMatrix P)ᴴ = toMatrix P⁻¹ := by
  have hscalar : star (Complex.I ^ P.phase.val) * CSS.sign (P.x ⬝ᵥ P.z)
      = Complex.I ^ (-P.phase + 2 * ((P.x ⬝ᵥ P.z).val : ZMod 4)).val := by
    rw [I_pow_val_add, ← star_I_pow_val, I_pow_two_val]
    congr 1
  simp only [toMatrix, Matrix.conjTranspose_smul, conjTranspose_pauli, inv_phase, inv_x, inv_z]
  rw [smul_smul, hscalar]

/-- **Unitarity.** For every `P : PauliGroup n`, `toMatrix P` lies in
`Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
theorem toMatrix_mem_unitaryGroup {n : ℕ} (P : PauliGroup n) :
    toMatrix P ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_toMatrix,
    ← toMatrix_mul, mul_inv_cancel, toMatrix_one]

private theorem I_pow_double_add {k : ZMod 4} {b : ZMod 2} :
    Complex.I ^ (k + k + 2 * (b.val : ZMod 4)).val = 1 ∨
      Complex.I ^ (k + k + 2 * (b.val : ZMod 4)).val = -1 := by
  have hval : ∀ kk : ZMod 4, ∀ bb : ZMod 2, (kk + kk + 2 * (bb.val : ZMod 4)).val = 0 ∨
      (kk + kk + 2 * (bb.val : ZMod 4)).val = 2 := by
    decide
  rcases hval k b with e | e <;> rw [e]
  · left
    simp
  · right
    simp [pow_two, Complex.I_mul_I]

/-- **Squares.** For every `P : PauliGroup n`, `toMatrix P * toMatrix P` is `1` or `-1`. -/
theorem toMatrix_mul_self {n : ℕ} (P : PauliGroup n) :
    toMatrix P * toMatrix P = 1 ∨ toMatrix P * toMatrix P = -1 := by
  rw [← toMatrix_mul]
  have hphase : (P * P).phase = P.phase + P.phase + 2 * ((P.z ⬝ᵥ P.x).val : ZMod 4) :=
    mul_phase _ _
  have hx : (P * P).x = 0 := by simp only [mul_x, CSS.add_self_eq_zero]
  have hz : (P * P).z = 0 := by simp only [mul_z, CSS.add_self_eq_zero]
  have hbase : toMatrix (P * P)
      = Complex.I ^ (P * P).phase.val • CSS.pauli (P * P).x (P * P).z := rfl
  rw [hbase, hphase, hx, hz, pauli_zero_zero]
  rcases I_pow_double_add (k := P.phase) (b := P.z ⬝ᵥ P.x) with hs | hs <;> rw [hs]
  · left
    simp
  · right
    rw [neg_smul, one_smul]

/-- **Hermitian elements.** For `P : PauliGroup n`, `toMatrix P` is Hermitian exactly when
`P * P = 1`. -/
theorem isHermitian_toMatrix_iff {n : ℕ} (P : PauliGroup n) :
    (toMatrix P).IsHermitian ↔ P * P = 1 := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_toMatrix]
  constructor
  · intro h
    have hinj := toMatrix_injective h
    have h2 : P * P⁻¹ = P * P := congrArg (P * ·) hinj
    rw [mul_inv_cancel] at h2
    exact h2.symm
  · intro h
    exact congrArg toMatrix (eq_inv_of_mul_eq_one_left h).symm

/-- **Binary vector.** The pair `(x, z) ∈ F₂ⁿ × F₂ⁿ` of `⟨k, x, z⟩`; the phase is forgotten. -/
def vec {n : ℕ} (P : PauliGroup n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (P.x, P.z)

/-- **Products become sums.** `(P * Q).vec = P.vec + Q.vec` for all `P Q : PauliGroup n`. -/
theorem vec_mul {n : ℕ} (P Q : PauliGroup n) : (P * Q).vec = P.vec + Q.vec := by
  rfl

/-- **Symplectic form.** The bilinear form `ω((x, z), (x', z')) = x · z' + x' · z` over `ZMod 2`
on `F₂ⁿ × F₂ⁿ`, built from `dotProductBilin`. -/
noncomputable def symplecticForm (n : ℕ) :
    LinearMap.BilinForm (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  ((dotProductBilin (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.fst (ZMod 2) _ _)
      (LinearMap.snd (ZMod 2) _ _)) +
    ((dotProductBilin (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.fst (ZMod 2) _ _)
      (LinearMap.snd (ZMod 2) _ _)).flip

/-- **Value of the symplectic form.** `symplecticForm n v w = v.1 · w.2 + w.1 · v.2`. -/
theorem symplecticForm_apply {n : ℕ} (v w : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticForm n v w = v.1 ⬝ᵥ w.2 + w.1 ⬝ᵥ v.2 := by
  simp [symplecticForm]

/-- **The form is alternating.** `symplecticForm n v v = 0` for every `v`. -/
theorem isAlt_symplecticForm {n : ℕ} : (symplecticForm n).IsAlt := by
  intro v
  rw [symplecticForm_apply]
  exact CharTwo.add_self_eq_zero _

/-- **The form is nondegenerate.** If `symplecticForm n v w = 0` for all `w` then `v = 0`, and the
same in the second argument. -/
theorem nondegenerate_symplecticForm {n : ℕ} : (symplecticForm n).Nondegenerate := by
  have hleft : (symplecticForm n).SeparatingLeft := by
    intro v h
    obtain ⟨x, z⟩ := v
    have hx : x = 0 := by
      funext i
      have h1 := h (0, Pi.single i 1)
      rw [symplecticForm_apply] at h1
      simpa using h1
    have hz : z = 0 := by
      funext i
      have h1 := h (Pi.single i 1, 0)
      rw [symplecticForm_apply] at h1
      simpa using h1
    simp [hx, hz]
  have hsymm : ∀ v w, symplecticForm n v w = symplecticForm n w v := by
    intro v w
    rw [symplecticForm_apply, symplecticForm_apply, add_comm]
  exact ⟨hleft, fun w h => hleft w fun v => (hsymm w v).trans (h v)⟩

/-- **Commutation rule.** For `P Q : PauliGroup n`,
`toMatrix P * toMatrix Q = sign ω • (toMatrix Q * toMatrix P)` with
`ω = symplecticForm n P.vec Q.vec` and `sign ω = (-1) ^ ω.val`
(`Cslib.CodingTheory.CSS.sign`): the operators commute when `ω = 0` and anticommute when
`ω = 1`. -/
theorem toMatrix_mul_toMatrix {n : ℕ} (P Q : PauliGroup n) :
    toMatrix P * toMatrix Q =
      sign (symplecticForm n P.vec Q.vec) • (toMatrix Q * toMatrix P) := by
  have hscalar : (-1 : ℂ) ^ (P.z ⬝ᵥ Q.x).val
      = sign (symplecticForm n P.vec Q.vec) * (-1 : ℂ) ^ (Q.z ⬝ᵥ P.x).val := by
    have hω : symplecticForm n P.vec Q.vec = (Q.z ⬝ᵥ P.x) + (P.z ⬝ᵥ Q.x) := by
      rw [symplecticForm_apply]
      change P.x ⬝ᵥ Q.z + Q.x ⬝ᵥ P.z = (Q.z ⬝ᵥ P.x) + (P.z ⬝ᵥ Q.x)
      rw [dotProduct_comm P.x Q.z, dotProduct_comm Q.x P.z]
    rw [hω, CSS.sign_add]
    change sign (P.z ⬝ᵥ Q.x)
      = (sign (Q.z ⬝ᵥ P.x) * sign (P.z ⬝ᵥ Q.x)) * sign (Q.z ⬝ᵥ P.x)
    have h2 := CSS.sign_mul_self (Q.z ⬝ᵥ P.x)
    linear_combination -sign (P.z ⬝ᵥ Q.x) * h2
  unfold toMatrix
  rw [StabilizerCode.pauli_eq_pauliXZ, StabilizerCode.pauli_eq_pauliXZ,
    smul_mul_smul_comm, smul_mul_smul_comm,
    MathlibExt.Quantum.PauliXZ.pauliXZ_mul,
    MathlibExt.Quantum.PauliXZ.pauliXZ_mul, smul_smul, smul_smul, smul_smul,
    add_comm Q.x P.x, add_comm Q.z P.z]
  congr 1
  linear_combination (Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val) * hscalar

private theorem toMatrix_apply_ne_zero {n : ℕ} (P : PauliGroup n) :
    toMatrix P P.x 0 ≠ 0 := by
  unfold toMatrix
  rw [Matrix.smul_apply, smul_eq_mul]
  have hpauli : pauli P.x P.z P.x 0 = 1 := by
    simp only [pauli, Matrix.of_apply, zero_add, ite_true, dotProduct_zero,
      CSS.sign_zero]
  rw [hpauli, mul_one]
  exact pow_ne_zero _ Complex.I_ne_zero

/-- **Commuting operators.** For `P Q : PauliGroup n`, `toMatrix P` and `toMatrix Q` commute
exactly when `symplecticForm n P.vec Q.vec = 0`. -/
theorem commute_toMatrix_iff {n : ℕ} (P Q : PauliGroup n) :
    Commute (toMatrix P) (toMatrix Q) ↔ symplecticForm n P.vec Q.vec = 0 := by
  constructor
  · intro h
    have hall : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hall (symplecticForm n P.vec Q.vec) with h0 | h1
    · exact h0
    · exfalso
      have hcomm := toMatrix_mul_toMatrix P Q
      rw [h1, CSS.sign_one] at hcomm
      have heq := h.eq
      have h2 := heq.symm.trans hcomm
      rw [← toMatrix_mul Q P] at h2
      have hentry := toMatrix_apply_ne_zero (Q * P)
      have h3 := congrArg (fun M => M (Q * P).x 0) h2
      simp only [Matrix.smul_apply, smul_eq_mul] at h3
      have he0 : toMatrix (Q * P) (Q * P).x 0 = 0 := by
        linear_combination (1 / 2 : ℂ) * h3
      exact hentry he0
  · intro h0
    have hcomm := toMatrix_mul_toMatrix P Q
    rw [h0, CSS.sign_zero, one_smul] at hcomm
    exact hcomm

/-- **Commuting elements.** `P` and `Q` commute in the group `PauliGroup n` exactly when
`symplecticForm n P.vec Q.vec = 0`. -/
theorem commute_iff {n : ℕ} (P Q : PauliGroup n) :
    Commute P Q ↔ symplecticForm n P.vec Q.vec = 0 := by
  rw [← commute_toMatrix_iff]
  constructor
  · intro h
    have e := congrArg toMatrix h.eq
    rw [toMatrix_mul, toMatrix_mul] at e
    exact e
  · intro h
    have e := h.eq
    rw [← toMatrix_mul, ← toMatrix_mul] at e
    exact toMatrix_injective e

end PauliGroup

/-- **Stabilizer tableau** on `n` qubits: `n` rows in `PauliGroup n`, the generators. Row `j`
holds the binary vector `(x_j, z_j)` and the phase `k_j` of the generator `i ^ k_j X^x_j Z^z_j`. -/
structure StabilizerTableau (n : ℕ) where
  /-- Row `j`: the generator `i ^ k_j X^x_j Z^z_j`. -/
  row : Fin n → PauliGroup n

namespace StabilizerTableau

/-- **Semantics of a tableau.** The joint `+1` eigenspace of the rows, as the code space
`Cslib.CodingTheory.StabilizerCode.codeSpace` of the generators `i ^ k_j • X^x_j Z^z_j`. -/
noncomputable def stateSpace {n : ℕ} (T : StabilizerTableau n) :
    Submodule ℂ ((Fin n → ZMod 2) → ℂ) :=
  StabilizerCode.codeSpace (fun j => (T.row j).x) (fun j => (T.row j).z)
    (fun j => Complex.I ^ (T.row j).phase.val)

/-- **Joint `+1` eigenspace.** For a tableau `T` and `v : F₂ⁿ → ℂ`, `v ∈ T.stateSpace` exactly
when `(T.row j).toMatrix *ᵥ v = v` for every row `j`. -/
theorem mem_stateSpace_iff {n : ℕ} (T : StabilizerTableau n) (v : (Fin n → ZMod 2) → ℂ) :
    v ∈ T.stateSpace ↔ ∀ j, (T.row j).toMatrix *ᵥ v = v := by
  simp only [stateSpace, StabilizerCode.codeSpace, StabilizerCode.generator,
    PauliGroup.toMatrix, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]

/-- **A stabilizer tableau determines one state.** Let `T` be a tableau whose rows square to `1`
(`hsq`), whose binary vectors have pairwise symplectic form `0` (`hcomm`), and whose binary vectors
are linearly independent over `ZMod 2` (`hind`). Then the joint `+1` eigenspace of the rows has
dimension `1`; de Wolf calls its unit vectors (equal up to a global phase) the stabilizer state
of `T`. -/
theorem finrank_stateSpace {n : ℕ} (T : StabilizerTableau n) (hsq : ∀ j, T.row j * T.row j = 1)
    (hcomm : ∀ j k, PauliGroup.symplecticForm n (T.row j).vec (T.row k).vec = 0)
    (hind : LinearIndependent (ZMod 2) fun j => (T.row j).vec) :
    Module.finrank ℂ T.stateSpace = 1 := by
  have hsqM : ∀ j, (T.row j).toMatrix * (T.row j).toMatrix = 1 := by
    intro j
    have h := congrArg PauliGroup.toMatrix (hsq j)
    simpa [PauliGroup.toMatrix_mul, PauliGroup.toMatrix_one] using h
  have hcommM : ∀ j k, Commute (T.row j).toMatrix (T.row k).toMatrix := by
    intro j k
    exact (PauliGroup.commute_toMatrix_iff _ _).mpr (hcomm j k)
  have h := StabilizerCode.finrank_stabilizerCode (fun j => (T.row j).x)
    (fun j => (T.row j).z) (fun j => Complex.I ^ (T.row j).phase.val)
    hsqM hcommM hind
  calc Module.finrank ℂ T.stateSpace
      = 2 ^ (n - n) := h
    _ = 1 := by simp

/-- **Tableau of a computational basis state.** For `x : F₂ⁿ`, row `j` is `(-1)^(x_j) Z_j`: the
element `⟨2 * (x j).val, 0, Pi.single j 1⟩`. -/
def ofBitString {n : ℕ} (x : Fin n → ZMod 2) : StabilizerTableau n :=
  ⟨fun j => ⟨2 * ((x j).val : ZMod 4), 0, Pi.single j 1⟩⟩

private theorem toMatrix_ofBitString_apply {n : ℕ} (x : Fin n → ZMod 2)
    (j : Fin n) (v : (Fin n → ZMod 2) → ℂ) (u : Fin n → ZMod 2) :
    (((ofBitString x).row j).toMatrix *ᵥ v) u
      = CSS.sign (x j + u j) * v u := by
  have hI : Complex.I ^ (2 * ((x j).val : ZMod 4)).val
      = CSS.sign (x j) := by
    simp only [CSS.sign, PauliGroup.I_pow_two_val]
  simp only [ofBitString, PauliGroup.toMatrix, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, CSS.pauli_mulVec_apply, add_zero,
    single_dotProduct, one_mul]
  rw [hI, ← mul_assoc, ← CSS.sign_add]

/-- **The state of `ofBitString x`.** For `x : F₂ⁿ`, the joint `+1` eigenspace of the rows
`(-1)^(x_j) Z_j` is the line through the basis vector `|x⟩ = Pi.single x 1`. -/
theorem stateSpace_ofBitString {n : ℕ} (x : Fin n → ZMod 2) :
    (ofBitString x).stateSpace = ℂ ∙ (Pi.single x 1 : (Fin n → ZMod 2) → ℂ) := by
  ext v
  simp only [mem_stateSpace_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨v x, ?_⟩
    funext u
    by_cases hux : u = x
    · rw [hux]
      simp [Pi.smul_apply, smul_eq_mul]
    · have hne : ∃ j, u j ≠ x j := by
        have hnot : ¬ ∀ j, u j = x j := by
          intro hall
          apply hux
          funext j
          exact hall j
        exact not_forall.mp hnot
      obtain ⟨j, hne_j⟩ := hne
      have h_cong : (((ofBitString x).row j).toMatrix *ᵥ v) u = v u :=
        congrFun (h j) u
      have h_act := toMatrix_ofBitString_apply x j v u
      have h_eq : CSS.sign (x j + u j) * v u = v u :=
        h_act.symm.trans h_cong
      have hall2 : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
      have h_add' : u j + x j = 1 := hall2 _ _ hne_j
      have h_add : x j + u j = 1 := by
        calc x j + u j = u j + x j := add_comm _ _
        _ = 1 := h_add'
      have h_sign : CSS.sign (x j + u j) = -1 := by
        rw [h_add, CSS.sign_one]
      rw [h_sign] at h_eq
      have h_neg : v u = - v u := by
        calc v u = -1 * v u := h_eq.symm
        _ = - v u := neg_one_mul (v u)
      have h0 : v u + v u = 0 := by
        nth_rewrite 2 [h_neg]
        exact add_neg_cancel (v u)
      have hv0 : v u = 0 := _root_.add_self_eq_zero.mp h0
      simp [hv0, Pi.smul_apply, smul_eq_mul, hux]
  · rintro ⟨a, rfl⟩
    intro j
    have h_single : ((ofBitString x).row j).toMatrix *ᵥ
        (Pi.single x 1 : (Fin n → ZMod 2) → ℂ)
        = Pi.single x 1 := by
      funext u
      by_cases hux : u = x
      · rw [hux]
        have h_add0 : x j + x j = 0 := by
          have hall0 : ∀ b : ZMod 2, b + b = 0 := by decide
          exact hall0 _
        simp [toMatrix_ofBitString_apply, h_add0, CSS.sign_zero]
      · have h_su : (Pi.single x 1 : (Fin n → ZMod 2) → ℂ) u = 0 := by
          simp [hux]
        simp [toMatrix_ofBitString_apply, h_su]
    calc ((ofBitString x).row j).toMatrix *ᵥ (a • Pi.single x 1)
        = a • (((ofBitString x).row j).toMatrix *ᵥ Pi.single x 1) :=
          Matrix.mulVec_smul _ _ _
      _ = a • Pi.single x 1 := by rw [h_single]

/-- **The tableau of `|0…0⟩` is `Z_0, …, Z_{n-1}`** (rows and qubits indexed from `0`). Row `j`
of `ofBitString 0` is `⟨0, 0, Pi.single j 1⟩`, the operator `Z_j`. -/
theorem ofBitString_zero_row {n : ℕ} (j : Fin n) :
    (ofBitString (0 : Fin n → ZMod 2)).row j = ⟨0, 0, Pi.single j 1⟩ := by
  simp [ofBitString]

end StabilizerTableau

end Cslib.CodingTheory
