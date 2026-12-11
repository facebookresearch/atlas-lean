/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fourier blocks of centrosymmetric matrices

In even order, pair each index in the first half with the reversed index in the second half.
The columns `(I,J)` and `(I,-J)` span the two parity spaces. The negative coordinates here
are in paired order: reverse their rows and columns to obtain the lower block in the convention
of Ardiyansyah, Kosta and Roca-Lacostena. A single polynomial represents a primary matrix
function on a fixed finite spectrum (Hermite interpolation); independent logarithms of the
two blocks need not use the same polynomial.
-/

@[expose] public section

namespace Matrix.Centrosymmetric

open Matrix Polynomial NormedSpace
open scoped Matrix

variable {n : ℕ} {K : Type*}

/-- Reflection in an even alphabet with two successive halves of length `n` exchanges the
halves and reverses the index within each half.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.2. -/
def reflect : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | .inl i => .inr i.rev
  | .inr i => .inl i.rev

/-- For two blocks `U,V` over a field (with totalized division), with indices `Fin n`, the
reconstructed matrix has upper blocks `(U+V)/2` and `(U-V)J/2`; reflection supplies the
lower blocks. The negative Fourier basis is in paired order.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemmas 5.6–5.7. -/
def ofBlocks [Field K] (U V : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks (of fun i j => (U i j + V i j) / 2)
    (of fun i j => (U i j.rev - V i j.rev) / 2)
    (of fun i j => (U i.rev j - V i.rev j) / 2)
    (of fun i j => (U i.rev j.rev + V i.rev j.rev) / 2)

/-- Over a characteristic-zero field, a matrix on two halves of length `n` is invariant under
simultaneous reflection of row and column exactly when it is reconstructed from two blocks.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemmas 5.6–5.7. -/
theorem exists_blocks_iff [Field K] [CharZero K]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (∃ U V, ofBlocks U V = M) ↔ ∀ i j, M (reflect i) (reflect j) = M i j := by
  constructor
  · rintro ⟨U, V, rfl⟩ (i | i) (j | j) <;> simp [ofBlocks, reflect]
  · intro h
    let A := M.toBlocks₁₁
    let B : Matrix (Fin n) (Fin n) K := of fun i j => M (.inl i) (.inr j.rev)
    refine ⟨A + B, A - B, ?_⟩
    ext (i | i) (j | j)
    · simp [ofBlocks, A, B, toBlocks₁₁]
    · simp [ofBlocks, A, B, toBlocks₁₁]
    · simpa [ofBlocks, A, B, toBlocks₁₁, reflect] using h (.inr i) (.inl j)
    · simpa [ofBlocks, A, B, toBlocks₁₁, reflect] using h (.inr i) (.inr j)

private theorem blocks_inj [Field K] [CharZero K] {A B C D : Matrix (Fin n) (Fin n) K}
    (h : ofBlocks A B = ofBlocks C D) : A = C ∧ B = D := by
  constructor <;> ext i j
  all_goals
    have h₁ := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K =>
      X (.inl i) (.inl j)) h
    have h₂ := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K =>
      X (.inl i) (.inr j.rev)) h
    have ha : A i j + B i j = C i j + D i j := by simpa [ofBlocks] using h₁
    have hb : A i j - B i j = C i j - D i j := by simpa [ofBlocks] using h₂
  · linear_combination (ha + hb) / 2
  · linear_combination (ha - hb) / 2

private abbrev J (K : Type*) [Zero K] [One K] (n : ℕ) :=
  (@Fin.revPerm n).permMatrix K

private theorem J_left [Semiring K] (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (J K n * A) i j = A i.rev j := by
  simp [J, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply]

private theorem J_right [Semiring K] (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (A * J K n) i j = A i j.rev := by
  simp [J, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply]

private theorem J_sq [Semiring K] : J K n * J K n = 1 := by
  have h : (Fin.revPerm * Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by ext; simp
  rw [J, ← permMatrix_mul, h, permMatrix_one]

private theorem J_transpose [Semiring K] : (J K n)ᵀ = J K n := by
  simp [J, Equiv.Perm.inv_def]

private def basisMatrix (K : Type*) [Field K] (n : ℕ) :=
  fromBlocks (1 : Matrix (Fin n) (Fin n) K) 1 (J K n) (-J K n)

private theorem basis_square [Field K] :
    (basisMatrix K n)ᵀ * basisMatrix K n = (2 : K) • 1 ∧
      basisMatrix K n * (basisMatrix K n)ᵀ = (2 : K) • 1 := by
  constructor <;>
    simp only [basisMatrix, fromBlocks_transpose, transpose_one, transpose_neg, J_transpose,
      fromBlocks_multiply, one_mul, mul_one, neg_mul, mul_neg, neg_neg, J_sq,
      add_neg_cancel] <;>
    rw [← fromBlocks_one (l := Fin n) (m := Fin n), fromBlocks_smul] <;> simp [two_smul]

private noncomputable def basisUnit (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ˣ where
  val := basisMatrix K n
  inv := (2 : K)⁻¹ • (basisMatrix K n)ᵀ
  val_inv := by rw [Matrix.mul_smul, basis_square.2, smul_smul]; simp
  inv_val := by rw [Matrix.smul_mul, basis_square.1, smul_smul]; simp

private theorem basis_conj [Field K] [CharZero K] (U V : Matrix (Fin n) (Fin n) K) :
    (basisUnit K n).val * fromBlocks U 0 0 V * (basisUnit K n).inv = ofBlocks U V := by
  change basisMatrix K n * _ * ((2 : K)⁻¹ • (basisMatrix K n)ᵀ) = _
  rw [Matrix.mul_smul]
  simp only [basisMatrix, fromBlocks_transpose, transpose_one, transpose_neg, J_transpose,
    fromBlocks_multiply, mul_zero, one_mul, mul_one, zero_add, add_zero,
    neg_mul, mul_neg, neg_neg, fromBlocks_smul]
  ext (i | i) (j | j) <;> simp [ofBlocks, J_left, J_right, div_eq_mul_inv] <;> ring

/-- For even order `2n`, the real orthogonal Fourier matrix has block rows `(I,I)` and
`(J,-J)`, divided by `√2`, where `J` reverses the `n` indices.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.4
(normalized, with the negative basis in paired order). -/
noncomputable def fourier (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (Real.sqrt 2)⁻¹ • fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 1
    (Fin.revPerm.permMatrix ℝ) (-Fin.revPerm.permMatrix ℝ)

private theorem fourier_eq : fourier n = (Real.sqrt 2)⁻¹ • basisMatrix ℝ n := rfl

private theorem norm_factor : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]

/-- For any half-size `n`, the real Fourier matrix is orthogonal on both sides.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.4. -/
theorem fourier_orthogonal (n : ℕ) :
    (fourier n)ᵀ * fourier n = 1 ∧ fourier n * (fourier n)ᵀ = 1 := by
  constructor <;> simp only [fourier_eq, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, basis_square.1, basis_square.2] <;> rw [← mul_assoc, norm_factor] <;> norm_num

/-- For a real matrix invariant under simultaneous reflection in even order `2n`, orthogonal
Fourier conjugation has blocks `A + JB` and `A - JB`, where `A` and `B` are its upper-left
and lower-left blocks and `J` reverses the `n` indices.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.6. -/
theorem fourier_diagonalizes (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (h : ∀ i j, M (reflect i) (reflect j) = M i j) :
    (fourier n)ᵀ * M * fourier n =
      fromBlocks (M.toBlocks₁₁ + Fin.revPerm.permMatrix ℝ * M.toBlocks₂₁) 0 0
        (M.toBlocks₁₁ - Fin.revPerm.permMatrix ℝ * M.toBlocks₂₁) := by
  obtain ⟨U, V, rfl⟩ := (exists_blocks_iff M).mpr h
  have hb : U = (ofBlocks U V).toBlocks₁₁ + J ℝ n * (ofBlocks U V).toBlocks₂₁ ∧
      V = (ofBlocks U V).toBlocks₁₁ - J ℝ n * (ofBlocks U V).toBlocks₂₁ := by
    constructor <;> ext i j <;> simp [J_left, toBlocks₁₁, toBlocks₂₁, ofBlocks] <;> ring
  rw [← hb.1, ← hb.2]
  let D := fromBlocks U 0 0 V
  have hrep : fourier n * D * (fourier n)ᵀ = ofBlocks U V := by
    rw [← basis_conj]
    change _ = basisMatrix ℝ n * D * ((2 : ℝ)⁻¹ • (basisMatrix ℝ n)ᵀ)
    simp only [fourier_eq, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, norm_factor]
  rw [← hrep]
  change (fourier n)ᵀ * (fourier n * D * (fourier n)ᵀ) * fourier n = D
  calc
    _ = ((fourier n)ᵀ * fourier n) * D * ((fourier n)ᵀ * fourier n) := by
      simp only [Matrix.mul_assoc]
    _ = D := by simp [(fourier_orthogonal n).1]

private def diagonalHom (K : Type*) [Field K] (n : ℕ) :
    (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₐ[K]
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K where
  toFun x := fromBlocks x.1 0 0 x.2
  map_zero' := fromBlocks_zero
  map_one' := fromBlocks_one
  map_mul' x y := by simp [fromBlocks_multiply]
  map_add' x y := by simp [fromBlocks_add]
  commutes' c := by
    change fromBlocks (algebraMap K _ c) 0 0 (algebraMap K _ c) = algebraMap K _ c
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one (l := Fin n) (m := Fin n), fromBlocks_smul]; simp

private def innerHom {R : Type*} [Field K] [Ring R] [Algebra K R] (u : Rˣ) : R →ₐ[K] R where
  toFun a := ↑u * a * ↑u⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  map_mul' a b := by simp [mul_assoc]
  commutes' c := by rw [← Algebra.commutes]; simp [mul_assoc]

private noncomputable def blockHom (K : Type*) [Field K] [CharZero K] (n : ℕ) :=
  (innerHom (K := K) (basisUnit K n)).comp (diagonalHom K n)

private theorem blockHom_apply [Field K] [CharZero K] (U V : Matrix (Fin n) (Fin n) K) :
    blockHom K n (U, V) = ofBlocks U V := basis_conj U V

open scoped Matrix.Norms.Operator in
private theorem exp_ofBlocks_aux [RCLike K] (U V : Matrix (Fin n) (Fin n) K) :
    exp (ofBlocks U V) = ofBlocks (exp U) (exp V) := by
  let f := blockHom K n
  let g := AlgHom.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  let k := AlgHom.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  have hf := NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hg := NormedSpace.map_exp g g.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hk := NormedSpace.map_exp k k.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hp : exp (U, V) = (exp U, exp V) := Prod.ext hg hk
  exact (congrArg exp (blockHom_apply U V)).symm.trans
    (hf.symm.trans ((congrArg f hp).trans (blockHom_apply _ _)))

/-- For real or complex Fourier blocks `U,V` of size `n`, matrix exponentiation acts
separately on the two blocks, in particular preserving centrosymmetry.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.8. -/
theorem exp_ofBlocks [RCLike K] (U V : Matrix (Fin n) (Fin n) K) :
    exp (ofBlocks U V) = ofBlocks (exp U) (exp V) := by
  open scoped Matrix.Norms.Operator in
  exact exp_ofBlocks_aux U V

/-- For real or complex blocks `U,V` on `Fin n`, the reconstructed matrix has a logarithm
invariant under simultaneous row and column reflection if and only if both blocks admit
logarithms over the same scalar field. No branch compatibility is needed for this claim.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.8. -/
theorem exists_log_iff [RCLike K] (U V : Matrix (Fin n) (Fin n) K) :
    (∃ L, (∀ i j, L (reflect i) (reflect j) = L i j) ∧ exp L = ofBlocks U V) ↔
      (∃ X, exp X = U) ∧ (∃ Y, exp Y = V) := by
  constructor
  · rintro ⟨L, hc, he⟩
    obtain ⟨X, Y, rfl⟩ := (exists_blocks_iff L).mpr hc
    rw [exp_ofBlocks] at he
    exact ⟨⟨X, (blocks_inj he).1⟩, ⟨Y, (blocks_inj he).2⟩⟩
  · rintro ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩
    exact ⟨ofBlocks X Y, (exists_blocks_iff _).mp ⟨X, Y, rfl⟩, exp_ofBlocks X Y⟩

/-- A single polynomial `p` over a characteristic-zero field acts separately on the two
size-`n` Fourier blocks. In the primary matrix-function calculus `p` is the common Hermite
interpolating polynomial, so repeated eigenvalues do not acquire independent branches.
Sources: Higham, *Functions of Matrices* (2008), Definition 1.4; applied here to the
block decomposition of Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, §5. -/
theorem aeval_ofBlocks [Field K] [CharZero K] (U V : Matrix (Fin n) (Fin n) K) (p : K[X]) :
    aeval (ofBlocks U V) p = ofBlocks (aeval U p) (aeval V p) := by
  rw [← blockHom_apply, aeval_algHom_apply]
  refine Eq.trans ?_ (blockHom_apply _ _)
  apply congrArg (blockHom K n)
  exact Prod.ext (aeval_algHom_apply (AlgHom.fst K _ _) (U, V) p).symm
    (aeval_algHom_apply (AlgHom.snd K _ _) (U, V) p).symm

/-- For an order-`n` matrix over a semiring, conjugation by the anti-diagonal exchange matrix
fixes the matrix exactly when simultaneous reversal fixes every entry.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.2. -/
theorem exchange_conj_iff [Semiring K] (M : Matrix (Fin n) (Fin n) K) :
    Fin.revPerm.permMatrix K * M * Fin.revPerm.permMatrix K = M ↔
      ∀ i j : Fin n, M i.rev j.rev = M i j := by
  change J K n * M * J K n = M ↔ _
  rw [← Matrix.ext_iff]
  simp only [J_right, J_left]

open scoped Matrix.Norms.Operator in
/-- In every order `n`, if simultaneous index reversal fixes a real or complex matrix `M`,
then it also fixes its matrix exponential.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, §5.2; derived here
by applying the exponential to the reversal automorphism. -/
theorem exp_reversal [RCLike K] (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j : Fin n, M i.rev j.rev = M i j) (i j : Fin n) : (exp M) i.rev j.rev = exp M i j := by
  let e := reindexAlgEquiv K K (@Fin.revPerm n)
  have he : e M = M := Matrix.ext h
  have hx := NormedSpace.map_exp e e.toLinearMap.continuous_of_finiteDimensional M
  exact congrFun (congrFun (hx.trans (congrArg exp he)) i) j

/-- For any order `n` and any polynomial `p` over a field, if simultaneous reversal fixes
`M`, it fixes `p(M)`; in particular this applies to the common interpolating polynomial
representing a primary function at `M`.
Sources: Higham, *Functions of Matrices* (2008), Definition 1.4; applied here to the
reversal symmetry in Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, §5.2. -/
theorem aeval_reversal [Field K] (M : Matrix (Fin n) (Fin n) K) (p : K[X])
    (h : ∀ i j : Fin n, M i.rev j.rev = M i j) (i j : Fin n) :
    aeval M p i.rev j.rev = aeval M p i j := by
  let e := reindexAlgEquiv K K (@Fin.revPerm n)
  have he : e M = M := Matrix.ext h
  have hx := (aeval_algHom_apply e M p).symm.trans (congrArg (fun x => aeval x p) he)
  exact congrFun (congrFun hx i) j

/-- Over the real or complex numbers, a matrix reconstructed from size-`n` blocks `X,Y` is
a primary logarithm of the matrix reconstructed from `U,V` exactly when `exp X = U`,
`exp Y = V`, and a single polynomial represents `X` on `U` and `Y` on `V`.
Sources: derived here from Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2,
Theorems 5.8 and 5.11, using Higham, *Functions of Matrices* (2008), Definition 1.4. -/
theorem primary_log_iff [RCLike K] (U V X Y : Matrix (Fin n) (Fin n) K) :
    (exp (ofBlocks X Y) = ofBlocks U V ∧
      ∃ p : K[X], aeval (ofBlocks U V) p = ofBlocks X Y) ↔
      exp X = U ∧ exp Y = V ∧ ∃ p : K[X], aeval U p = X ∧ aeval V p = Y := by
  simp only [exp_ofBlocks, aeval_ofBlocks]
  constructor
  · rintro ⟨he, p, hp⟩
    exact ⟨(blocks_inj he).1, (blocks_inj he).2, p, blocks_inj hp⟩
  · rintro ⟨he, hf, p, hp, hq⟩
    exact ⟨congrArg₂ ofBlocks he hf, p, congrArg₂ ofBlocks hp hq⟩

/-- Over the complex numbers, `πi [[1,-1],[-1,1]]` is a centrosymmetric logarithm of the
identity of size two but is not a polynomial in that identity, hence is not primary. Its
Fourier eigenvalues `0` and `2πi` use different logarithm branches at the same eigenvalue `1`.
Sources: counterexample derived here to the unrestricted primary-function assertion in
Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.11. -/
theorem identity_nonprimary_log :
    let L : Matrix (Fin 2) (Fin 2) ℂ := (Real.pi * Complex.I : ℂ) • !![1, -1; -1, 1]
    (∀ i j : Fin 2, L i.rev j.rev = L i j) ∧ exp L = 1 ∧
      ¬ ∃ p : ℂ[X], aeval (1 : Matrix (Fin 2) (Fin 2) ℂ) p = L := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := (Real.pi * Complex.I : ℂ) • !![1, -1; -1, 1]
  change (∀ i j, L i.rev j.rev = L i j) ∧ _ ∧ _
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨!![1, 1; 1, -1], !![1/2, 1/2; 1/2, -1/2],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]⟩
  let d : Fin 2 → ℂ := ![0, 2 * Real.pi * Complex.I]
  have hL : L = u.val * diagonal d * u.inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, u, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> ring
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · change exp L = 1
    rw [hL, u.inv_eq_val_inv, exp_units_conj u (diagonal d), exp_diagonal]
    have he : diagonal (exp d) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hd : exp d = (1 : Fin 2 → ℂ) := by
        funext i
        have hx := NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 2 => ℂ) i)
          (continuous_apply i) d
        change (exp d) i = exp (d i) at hx
        rw [hx, ← Complex.exp_eq_exp_ℂ]
        fin_cases i <;> simp [d, Complex.exp_two_pi_mul_I]
      rw [hd]; exact diagonal_one
    rw [he, mul_one]
    exact u.val_inv
  · rintro ⟨p, hp⟩
    have hscalar : aeval (1 : Matrix (Fin 2) (Fin 2) ℂ) p = algebraMap ℂ _ (p.eval 1) := by
      simpa using aeval_algebraMap_apply_eq_algebraMap_eval
        (A := Matrix (Fin 2) (Fin 2) ℂ) (1 : ℂ) p
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) (hscalar.symm.trans hp)
    simp [Algebra.algebraMap_eq_smul_one] at h

end Matrix.Centrosymmetric
