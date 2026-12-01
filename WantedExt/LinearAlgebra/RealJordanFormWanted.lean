/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm
import MathlibExt.LinearAlgebra.Matrix.RealJordanForm

/-! # Real Jordan canonical form -/

namespace WantedExt.LinearAlgebra.RealJordanFormWanted

open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)
open MathlibExt.LinearAlgebra.Matrix.RealJordanForm (realJordanBlock)

/-- Data for one block in a real Jordan form, including the length of its chain. -/
inductive Block
  | real (a : ℝ) (length : ℕ)
  | pair (a b : ℝ) (length : ℕ)

/-- The real coordinates in a block: one coordinate per chain position for a real
root, and the real and imaginary coordinates at each position for a conjugate pair. -/
def Block.Index : Block → Type
  | .real _ k => Fin k
  | .pair _ _ k => Fin k × Fin 2

/-- The real matrix of one block. -/
noncomputable def Block.matrix (B : Block) : Matrix B.Index B.Index ℝ :=
  match B with
  | .real a k => jordanBlock k a
  | .pair a b k => realJordanBlock k a b

/-- Blocks have positive length. For a pair, the root with positive imaginary part
is used as the representative. -/
def Block.Valid : Block → Prop
  | .real _ k => 0 < k
  | .pair _ b k => 0 < b ∧ 0 < k

/-- An ordered family of valid blocks represents `A` when some real change of basis
conjugates its block diagonal matrix to `A`. -/
def IsRealForm {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (blocks : Fin r → Block) : Prop :=
  (∀ i, (blocks i).Valid) ∧
    ∃ (e : (Σ i, (blocks i).Index) ≃ Fin n) (P : (Matrix (Fin n) (Fin n) ℝ)ˣ),
      A * P.val = P.val * Matrix.reindex e e (Matrix.blockDiagonal' fun i => (blocks i).matrix)

/-- A complex Jordan form of the complexification, with strictly positive block sizes. -/
def IsComplexForm {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (size : Fin r → ℕ)
    (root : Fin r → ℂ) : Prop :=
  (∀ i, 0 < size i) ∧
    ∃ (e : (Σ i, Fin (size i)) ≃ Fin n) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      A.map Complex.ofRealHom * P.val =
        P.val * Matrix.reindex e e (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i))

/-- The complex witnesses used to compare block multiplicities exist by the ordinary
Jordan theorem over the algebraically closed field `ℂ`. -/
theorem exists_complexForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (r : ℕ) (size : Fin r → ℕ) (root : Fin r → ℂ), IsComplexForm A size root := by
  obtain ⟨r, size, root, P, e, hsize, hP, h⟩ :=
    MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted.exists_jordan_normal_form_of_splits
      (A.map Complex.ofRealHom) (IsAlgClosed.splits _)
  obtain ⟨U, rfl⟩ := hP
  refine ⟨r, size, root, hsize, e, U, ?_⟩
  have hInv : U.val⁻¹ * U.val = 1 :=
    Matrix.nonsing_inv_mul (A := U.val) (Matrix.isUnits_det_units U)
  rw [h, mul_assoc, hInv, mul_one]

/-- Multiplicity of an exact block in a finite family. -/
noncomputable def multiplicity {r : ℕ} (blocks : Fin r → Block) (B : Block) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => blocks i = B).card

/-- Number of complex Jordan blocks with the specified root and chain length. -/
noncomputable def complexMultiplicity {r : ℕ} (size : Fin r → ℕ) (root : Fin r → ℂ)
    (z : ℂ) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => root i = z ∧ size i = k).card

/-- Nullity of the `k`-th power of a real square matrix, acting on column vectors. -/
noncomputable def powerNullity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (Matrix.toLinAlgEquiv' (A ^ k)))

/-- **Real Jordan form.** A real endomorphism has a basis with real Jordan blocks and
real blocks for conjugate pairs. In *every* such presentation, the block multiplicity at
a positive length is the second difference of the nullities of the powers of the
appropriate factor, with a factor of two for the nonreal case. Every complex Jordan
presentation of the same matrix gives the same multiplicity at a real root, and one
block at each of the two conjugate roots for every real conjugate-pair block.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*,
MATH 251, the theorem on the real Jordan canonical form. -/
theorem_wanted real_jordan_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ (r : ℕ) (blocks : Fin r → Block), IsRealForm A blocks) ∧
    ∀ {r : ℕ} (blocks : Fin r → Block), IsRealForm A blocks →
      (∀ (a : ℝ) (k : ℕ), 0 < k →
        let d := powerNullity (A - a • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + multiplicity blocks (.real a k)) ∧
      (∀ (a b : ℝ) (k : ℕ), 0 < b → 0 < k →
        let d := powerNullity ((A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2 +
          b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + 2 * multiplicity blocks (.pair a b k)) ∧
      ∀ {s : ℕ} (size : Fin s → ℕ) (root : Fin s → ℂ), IsComplexForm A size root →
        (∀ (a : ℝ) (k : ℕ),
          complexMultiplicity size root (a : ℂ) k = multiplicity blocks (.real a k)) ∧
        ∀ (a b : ℝ) (k : ℕ), 0 < b →
          complexMultiplicity size root ((a : ℂ) + b * Complex.I) k =
            multiplicity blocks (.pair a b k) ∧
          complexMultiplicity size root ((a : ℂ) - b * Complex.I) k =
            multiplicity blocks (.pair a b k)

/-- **Real descent of similarity.** Two real square matrices that are similar after
extending scalars to `ℂ` are already similar over `ℝ`.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*,
MATH 251, Corollary 1. -/
theorem_wanted real_similarity_of_complex_similarity {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      A.map Complex.ofRealHom * P.val = P.val * B.map Complex.ofRealHom) :
    ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, A * P.val = P.val * B

end WantedExt.LinearAlgebra.RealJordanFormWanted
