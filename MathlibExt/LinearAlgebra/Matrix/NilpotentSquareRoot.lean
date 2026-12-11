/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Reindex
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-! # Nilpotent operators with a square root -/

open Module LinearMap Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace Matrix

/-- Enumerate the even positions first and the odd positions second. -/
private def parityEquiv (n a b : ℕ) (hn : n = a + b) (hba : b ≤ a) (hab : a ≤ b + 1) :
    (Fin a ⊕ Fin b) ≃ Fin n where
  toFun := Sum.elim (fun i => ⟨2 * i.val, by omega⟩) (fun i => ⟨2 * i.val + 1, by omega⟩)
  invFun j := if h : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
    else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv := by
    rintro (i | i) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split
    · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv j := by
    dsimp only
    split <;> apply Fin.ext <;> dsimp <;> omega

/-- There is a two-step path from `i` to `j` exactly on the second superdiagonal. -/
private theorem nilpotentJordanBlock_sq_apply {K : Type*} [Field K] {n : ℕ} (i j : Fin n) :
    ((jordanBlock n (0 : K)) ^ 2) i j = if i.val + 2 = j.val then 1 else 0 := by
  rw [sq, Matrix.mul_apply]
  simp only [jordanBlock_apply, ite_self]
  by_cases h : i.val + 2 = j.val
  · let k : Fin n := ⟨i.val + 1, by omega⟩
    rw [ite_eq_left h, Finset.sum_eq_single k]
    · simp [k, show i.val + 1 + 1 = j.val by omega]
    · intro l _ hl
      have hne : i.val + 1 ≠ l.val := fun e => hl (Fin.ext e.symm)
      simp [hne]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i.val + 1 = k.val
    · have hkj : k.val + 1 ≠ j.val := by omega
      simp [hkj]
    · simp [hk]

private theorem reindex_jordanBlock_sq {K : Type*} [Field K] (n a b : ℕ) (hn : n = a + b)
    (hba : b ≤ a) (hab : a ≤ b + 1) :
    Matrix.reindex (parityEquiv n a b hn hba hab).symm (parityEquiv n a b hn hba hab).symm
        ((jordanBlock n (0 : K)) ^ 2) =
      Matrix.fromBlocks (jordanBlock a 0) 0 0 (jordanBlock b 0) := by
  ext i j
  change ((jordanBlock n (0 : K)) ^ 2) (parityEquiv n a b hn hba hab i)
    (parityEquiv n a b hn hba hab j) = _
  rw [nilpotentJordanBlock_sq_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (if 2 * i.val + 2 = 2 * j.val then (1 : K) else 0) = jordanBlock a 0 i j
      simp [jordanBlock_apply, show 2 * i.val + 2 = 2 * j.val ↔ i.val + 1 = j.val by omega]
    | inr j =>
      exact ite_eq_right (show 2 * i.val + 2 ≠ 2 * j.val + 1 by omega)
  | inr i =>
    cases j with
    | inl j =>
      exact ite_eq_right (show 2 * i.val + 1 + 2 ≠ 2 * j.val by omega)
    | inr j =>
      change (if 2 * i.val + 1 + 2 = 2 * j.val + 1 then (1 : K) else 0) = jordanBlock b 0 i j
      simp [jordanBlock_apply,
        show 2 * i.val + 1 + 2 = 2 * j.val + 1 ↔ i.val + 1 = j.val by omega]

end Matrix

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **A Jordan presentation in pairs of equal or consecutive sizes.**
The matrix in the witness basis consists of pairs of nilpotent Jordan blocks. The longer size
$a$ is positive and the shorter size $b$ satisfies $b≤a≤b+1$. A zero shorter size contributes
no coordinates: the pair $(1,0)$ denotes a single unpaired size-one block. Groups can be listed
in any order, and the empty family represents the zero-dimensional space.

Source: P. J. Psarrakos, *On the $m$th roots of a complex matrix*, Electron. J. Linear Algebra
**9** (2002), 32–41, [DOI](https://doi.org/10.13001/1081-3810.1071),
§3, property (P2), p. 38, and Corollary 3.3, p. 40,
uses an equivalent criterion in terms of nullity increments for complex matrices, attributing
the corollary to G. W. Cross and P. Lancaster (1974). The paired
Jordan presentation used here is derived from that description. -/
@[expose] public def HasPairedNilpotentJordanBlocks (T : End K V) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → ℕ) (v : Basis (Σ i, Fin (a i) ⊕ Fin (b i)) K V),
    (∀ i, 0 < a i ∧ b i ≤ a i ∧ a i ≤ b i + 1) ∧
    toMatrix v v T = blockDiagonal' fun i =>
      fromBlocks (jordanBlock (a i) (0 : K)) 0 0 (jordanBlock (b i) 0)

private theorem matrix_reindex_basis {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (v : Basis ι K V) (e : ι ≃ κ) (T : End K V) :
    toMatrix (v.reindex e) (v.reindex e) T = Matrix.reindex e e (toMatrix v v T) := by
  ext i j
  simp [toMatrix_apply, Basis.reindex_apply, Matrix.reindex_apply]

private theorem reindex_direct_blocks {ι : Type*} [DecidableEq ι] {n m : ι → Type*}
    (e : ∀ i, n i ≃ m i) (M : ∀ i, Matrix (n i) (n i) K) :
    Matrix.reindex (Equiv.sigmaCongrRight e) (Equiv.sigmaCongrRight e) (blockDiagonal' M) =
      blockDiagonal' fun i => Matrix.reindex (e i) (e i) (M i) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  change blockDiagonal' M ⟨i, (e i).symm x⟩ ⟨j, (e j).symm y⟩ = _
  by_cases h : i = j
  · subst j; simp [Matrix.reindex_apply]
  · rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ h]

private theorem split_squared_blocks {k : ℕ} (s a b : Fin k → ℕ) (hs : ∀ i, s i = a i + b i)
    (hba : ∀ i, b i ≤ a i) (hab : ∀ i, a i ≤ b i + 1) :
    ∃ e : (Σ i, Fin (s i)) ≃ (Σ i, Fin (a i) ⊕ Fin (b i)),
      Matrix.reindex e e ((blockDiagonal' fun i => jordanBlock (s i) (0 : K)) ^ 2) =
        blockDiagonal' fun i => fromBlocks (jordanBlock (a i) 0) 0 0 (jordanBlock (b i) 0) := by
  let e i := (Matrix.parityEquiv (s i) (a i) (b i) (hs i) (hba i) (hab i)).symm
  have he i := Matrix.reindex_jordanBlock_sq (K := K) (s i) (a i) (b i) (hs i) (hba i) (hab i)
  refine ⟨Equiv.sigmaCongrRight e, ?_⟩
  rw [← blockDiagonal'_pow, reindex_direct_blocks]
  exact congrArg blockDiagonal' (funext he)

/-- **A nilpotent operator has a square root exactly when its Jordan blocks can be paired.**
Over any field, a finite-dimensional nilpotent operator has a square root if and only if its
Jordan blocks can be placed in pairs whose sizes differ by at most one, with only size-one
blocks allowed to stand alone. No assumption on the characteristic is needed.

Source: P. J. Psarrakos, *On the $m$th roots of a complex matrix*, Electron. J. Linear Algebra
**9** (2002), 32–41, [DOI](https://doi.org/10.13001/1081-3810.1071),
§3, property (P2), p. 38, and Corollary 3.3, p. 40; the paper attributes the corollary to
G. W. Cross and P. Lancaster, *Linear and Multilinear Algebra* 1 (1974).
The paper states the complex square-root criterion as nonrepetition of odd nullity increments
and identifies each increment with the number of zero-eigenvalue blocks of at least that size.
The paired-block formulation for nilpotent operators and its arbitrary-field proof are derived
here. -/
public theorem exists_sq_eq_iff_pairedJordanBlocks [FiniteDimensional K V] (T : End K V)
    (hT : IsNilpotent T) : (∃ R : End K V, R ^ 2 = T) ↔ T.HasPairedNilpotentJordanBlocks := by
  classical
  constructor
  · rintro ⟨R, rfl⟩
    obtain ⟨k, d, u, _, _, hJ⟩ := R.exists_jordanBasis_of_isNilpotent hT.of_pow
    let s (i : Fin k) := d i + 1
    let a (i : Fin k) := (s i + 1) / 2
    let b (i : Fin k) := s i / 2
    have hpair (i) : 0 < a i ∧ b i ≤ a i ∧ a i ≤ b i + 1 := by dsimp [a, b, s]; omega
    obtain ⟨e, he⟩ := split_squared_blocks (K := K) s a b (fun i => by dsimp [a, b]; omega)
      (fun i => (hpair i).2.1) (fun i => (hpair i).2.2)
    refine ⟨k, a, b, u.reindex e, hpair, ?_⟩
    rw [matrix_reindex_basis, ← LinearMap.toMatrix_pow, hJ]; exact he
  · rintro ⟨k, a, b, v, hp, hTmat⟩
    let s (i : Fin k) := a i + b i
    obtain ⟨e, he⟩ := split_squared_blocks (K := K) s a b (fun _ => rfl)
      (fun i => (hp i).2.1) (fun i => (hp i).2.2)
    let J := blockDiagonal' fun i => jordanBlock (s i) (0 : K)
    refine ⟨Matrix.toLin v v (Matrix.reindex e e J), (toMatrix v v).injective ?_⟩
    rw [← LinearMap.toMatrix_pow, LinearMap.toMatrix_toLin, hTmat]
    exact ((Matrix.reindexAlgEquiv K K e).map_pow J 2).symm.trans he

end Module.End
