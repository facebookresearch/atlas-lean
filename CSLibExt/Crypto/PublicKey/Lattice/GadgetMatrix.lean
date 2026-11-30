/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The binary gadget vector and gadget matrix

At modulus `2 ^ w`, the gadget matrix puts one row of powers of two in each diagonal block.
The block index comes first and the bit index second. Bit decomposition uses exactly `w` bits
of each canonical representative, least significant first and padded with zeros. Multiplication
on the left by the gadget matrix reconstructs each vector, and hence each column of a matrix.
Multiplication of a row vector on the right by the gadget matrix instead expands its coordinates
into powers-of-two multiples.

Unlike the positive dimensions and modulus at least two in Micciancio–Peikert, the definitions
and identities also cover zero coordinates and zero width. At width zero the modulus is one,
so reconstruction from the empty tuple gives the unique residue. Gentry–Sahai–Waters use
`⌊log₂ q⌋ + 1` bits and apply the matrix operation rowwise; here `q = 2 ^ w`, so `w` bits
suffice for representatives less than `q`, and we use the transposed, columnwise convention.

## References

* Daniele Micciancio and Chris Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*, Advances in Cryptology – EUROCRYPT 2012, LNCS 7237 (2012), pp. 700–718, §2.
* Craig Gentry, Amit Sahai and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology –
  CRYPTO 2013, LNCS 8042 (2013), pp. 75–92, §1.3, pp. 80–81, and §2.3, p. 84.
-/

public section

namespace Cslib.Crypto.PublicKey.Lattice

open scoped Kronecker Matrix

/-- **Binary gadget vector.** The width-`w` vector over `ℤ/(2^w)` whose entry at index `j`
(starting at zero) is `2^j`. At `w = 0` the vector has no entries. This is the power-of-two
modulus case of the vector in Micciancio–Peikert, EUROCRYPT 2012, §2. -/
def gadgetVector (w : ℕ) (j : Fin w) : ZMod (2 ^ w) := ((2 : ℕ) ^ (j : ℕ) : ℕ)

/-- **Canonical representatives of gadget vector entries.** At any index `j : Fin w`, the
representative in `[0, 2^w)` of the width-`w` gadget entry is the natural number `2^j`. -/
theorem val_gadgetVector {w : ℕ} (j : Fin w) : (gadgetVector w j).val = 2 ^ (j : ℕ) := by
  rw [gadgetVector, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) j.isLt)]

/-- **Binary gadget matrix.** Over `ℤ/(2^w)`, the Kronecker product of the `ℓ × ℓ` identity
with the row of the width-`w` binary gadget vector. Columns are indexed by pairs `(k, j)`
(block, then bit). There are no columns if `ℓ = 0` or `w = 0`, and no rows if `ℓ = 0`.
This is the power-of-two modulus case of `G` in Micciancio–Peikert, EUROCRYPT 2012, §2. -/
def gadgetMatrix (ℓ w : ℕ) : Matrix (Fin ℓ) (Fin ℓ × Fin w) (ZMod (2 ^ w)) :=
  ((1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod (2 ^ w))) ⊗ₖ
    Matrix.replicateRow Unit (gadgetVector w)).submatrix (fun i ↦ (i, ())) id

/-- **Entries of the gadget matrix.** In row `i`, column `(k, j)` contains the residue
of `2^j` if `i = k`, and zero otherwise. -/
theorem gadgetMatrix_apply {ℓ w : ℕ} (i k : Fin ℓ) (j : Fin w) :
    gadgetMatrix ℓ w i (k, j) = if i = k then (↑(2 ^ (j : ℕ) : ℕ) : ZMod (2 ^ w)) else 0 := by
  simp [gadgetMatrix, Matrix.one_apply, gadgetVector, ite_mul]

/-- **Bit decomposition.** For a vector of `ℓ` coordinates over `ℤ/(2^w)`, entry `(i, j)` is
the `j`th binary bit of the canonical representative of coordinate `i`, as a residue, with the
least significant bit first and missing high bits set to zero. The output has no entries if
`w = 0` or `ℓ = 0`.
This is the width-`w` variant of `BitDecomp` in Gentry–Sahai–Waters, CRYPTO 2013, §1.3. -/
def bitDecomp {ℓ w : ℕ} (u : Fin ℓ → ZMod (2 ^ w)) (p : Fin ℓ × Fin w) : ZMod (2 ^ w) :=
  ((2 : ℕ).digits (u p.1).val).getD p.2 0

/-- **Bit decomposition by division.** At coordinate `(i, j)`, divide the canonical
representative of `u i` by `2^j`, take the remainder modulo two, and cast to `ℤ/(2^w)`. -/
theorem bitDecomp_apply {ℓ w : ℕ} (u : Fin ℓ → ZMod (2 ^ w)) (i : Fin ℓ) (j : Fin w) :
    bitDecomp u (i, j) = ↑((u i).val / 2 ^ (j : ℕ) % 2) := by
  rw [bitDecomp, Nat.getD_digits _ _ le_rfl]

/-- **Bit decomposition is binary.** Each entry of the decomposition is zero or one in
`ℤ/(2^w)`. -/
theorem bitDecomp_eq_zero_or_eq_one {ℓ w : ℕ} (u : Fin ℓ → ZMod (2 ^ w)) (p : Fin ℓ × Fin w) :
    bitDecomp u p = 0 ∨ bitDecomp u p = 1 := by
  rcases p with ⟨i, j⟩
  rw [bitDecomp_apply]
  rcases Nat.mod_two_eq_zero_or_one ((u i).val / 2 ^ (j : ℕ)) with h | h
  · exact Or.inl (by rw [h, Nat.cast_zero])
  · exact Or.inr (by rw [h, Nat.cast_one])

/-- **Reconstruction by the gadget matrix.** Multiplying the width-`w` binary decomposition
of any vector over `ℤ/(2^w)` by the gadget matrix recovers the vector. The identity includes
width zero, when `ℤ/(2^w)` is trivial. -/
theorem gadgetMatrix_mulVec_bitDecomp {ℓ w : ℕ} (u : Fin ℓ → ZMod (2 ^ w)) :
    gadgetMatrix ℓ w *ᵥ bitDecomp u = u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, gadgetMatrix_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, bitDecomp_apply]
  let a : Fin (2 ^ w) := ⟨(u i).val, ZMod.val_lt (u i)⟩
  have h : (∑ j : Fin w, ((u i).val / 2 ^ (j : ℕ) % 2) * 2 ^ (j : ℕ)) = (u i).val := by
    simpa only [finFunctionFinEquiv_apply, finFunctionFinEquiv_symm_apply_val, a] using
      congrArg Fin.val ((finFunctionFinEquiv (m := 2) (n := w)).apply_symm_apply a)
  calc
    _ = ((u i).val : ZMod (2 ^ w)) := by
      simpa only [Nat.cast_sum, Nat.cast_mul, mul_comm] using
        congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ w))) h
    _ = u i := ZMod.natCast_zmod_val (u i)

/-- **Columnwise reconstruction by the gadget matrix.** For a matrix over `ℤ/(2^w)` with
`ℓ` rows and any column index type, decompose each column into `ℓ` blocks of `w` bits. Left
multiplication by the gadget matrix recovers the original matrix, including at zero width. -/
theorem gadgetMatrix_mul_bitDecomp {ℓ w : ℕ} {ι : Type*}
    (U : Matrix (Fin ℓ) ι (ZMod (2 ^ w))) :
    gadgetMatrix ℓ w * Matrix.of (fun p j ↦ bitDecomp (U.col j) p) = U := by
  ext i j
  change (gadgetMatrix ℓ w * Matrix.of (fun p k ↦ bitDecomp (U.col k) p)).col j i = U.col j i
  rw [Matrix.col_mul_eq_mulVec_col]
  exact congrFun (gadgetMatrix_mulVec_bitDecomp (U.col j)) i

/-- **Powers of two by the gadget matrix.** At column `(i, j)`, right multiplication of a
row vector `s` over `ℤ/(2^w)` by the gadget matrix gives `s i * 2^j`. These are the width-`w`
coordinates of `Powersof2` from Gentry–Sahai–Waters, CRYPTO 2013, §1.3. -/
theorem vecMul_gadgetMatrix {ℓ w : ℕ} (s : Fin ℓ → ZMod (2 ^ w)) (i : Fin ℓ) (j : Fin w) :
    (s ᵥ* gadgetMatrix ℓ w) (i, j) = s i * 2 ^ (j : ℕ) := by
  simp [Matrix.vecMul, dotProduct, gadgetMatrix_apply, mul_ite]

end Cslib.Crypto.PublicKey.Lattice
