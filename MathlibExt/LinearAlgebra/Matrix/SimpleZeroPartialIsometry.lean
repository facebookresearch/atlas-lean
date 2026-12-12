/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Unitary similarity of partial isometries with a simple zero

We remove a nonzero eigenvalue using an invariant hyperplane. The off-diagonal column of the
resulting block form is determined up to phase: it is orthogonal to the range of the compression,
whose orthogonal complement has dimension one.
-/

namespace Matrix
namespace SimpleZero

open Polynomial
open scoped ComplexConjugate ComplexOrder

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev Col (ι : Type*) := Matrix ι Unit ℂ
private abbrev scalar₁ (z : ℂ) : M Unit := z • (1 : M Unit)
private abbrev border {ι : Type*} (T : M ι) (f : Col ι) (z : ℂ) := fromBlocks T f 0 (scalar₁ z)

private lemma char_border {ι : Type*} [Fintype ι] [DecidableEq ι] (T : M ι) (f : Col ι) (z : ℂ) :
    (border T f z).charpoly = T.charpoly * (X - C z) := by
  have h : scalar₁ z = diagonal (fun _ : Unit ↦ z) := by ext i j; cases i; cases j; simp [scalar₁]
  simp [border, h, charpoly_fromBlocks_zero₂₁, charpoly_diagonal]

private lemma peel {ι : Type*} [Fintype ι] (T : M ι) (f : Col ι) {z : ℂ} (hz : z ≠ 0)
    (h : border T f z * (border T f z)ᴴ * border T f z = border T f z) :
    T * Tᴴ * T = T ∧ Tᴴ * f = 0 ∧ fᴴ * f + (scalar₁ z)ᴴ * scalar₁ z = 1 := by
  -- The last block row of D(D*D) = D can be cancelled because its diagonal entry is nonzero.
  rw [Matrix.mul_assoc] at h
  simp only [border, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromBlocks_inj] at h
  obtain ⟨top, _, left, right⟩ := h
  have orth : fᴴ * T = 0 := by
    simpa [scalar₁, Matrix.smul_mul, hz] using left
  have orth' : Tᴴ * f = 0 := by simpa using congrArg conjTranspose orth
  refine ⟨by simpa [orth, Matrix.mul_assoc] using top, orth', ?_⟩
  change (z • (1 : M Unit)) * _ = z • (1 : M Unit) at right
  rw [Matrix.smul_mul, Matrix.one_mul] at right
  exact (smul_right_injective _ hz) right

private lemma phase {ι : Type*} [Fintype ι] [DecidableEq ι] (T : M ι)
    (simple : T.charpoly.rootMultiplicity 0 = 1) (f g : Col ι) (hf : Tᴴ * f = 0)
    (hg : Tᴴ * g = 0) (norm : fᴴ * f = gᴴ * g) :
    ∃ θ : ℂ, star θ * θ = 1 ∧ θ • f = g := by
  classical
  by_cases zero : f = 0
  · subst f
    have : g = 0 := conjTranspose_mul_self_eq_zero.mp (by simpa using norm.symm)
    exact ⟨1, by simp, by simp [this]⟩
  -- The algebraic multiplicity bounds the nullity of T, and T* has the same rank as T.
  let K := LinearMap.ker Tᴴ.mulVecLin
  have mem (v : Col ι) (hv : Tᴴ * v = 0) : (fun i ↦ v i ()) ∈ K :=
    funext fun i ↦ congrFun (congrFun hv i) ()
  let x : K := ⟨_, mem f hf⟩
  have hx : x ≠ 0 := by
    intro h; apply zero; ext i j; cases j; exact congrFun (congrArg Subtype.val h) i
  have dim : Module.finrank ℂ K = 1 := by
    have h := T.toLin'.finrank_eigenspace_le 0
    rw [Module.End.eigenspace_zero, charpoly_toLin', simple] at h
    have a := T.mulVecLin.finrank_range_add_finrank_ker
    have b := Tᴴ.mulVecLin.finrank_range_add_finrank_ker
    change T.rank + Module.finrank ℂ (LinearMap.ker T.toLin') = _ at a
    change Tᴴ.rank + Module.finrank ℂ K = _ at b
    rw [rank_conjTranspose] at b
    have pos : 0 < Module.finrank ℂ K := Module.finrank_pos_iff.mpr (nontrivial_of_ne x 0 hx)
    omega
  obtain ⟨θ, eq⟩ := exists_smul_eq_of_finrank_eq_one dim hx (⟨_, mem g hg⟩ : K)
  have he : θ • f = g := by ext i j; cases j; exact congrFun (congrArg Subtype.val eq) i
  refine ⟨θ, ?_, he⟩
  rw [← he, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at norm
  have ne : fᴴ * f ≠ 0 := fun h ↦ zero (conjTranspose_mul_self_eq_zero.mp h)
  exact (smul_left_injective ℂ ne) (norm.symm.trans (one_smul ℂ _).symm)

private lemma split {n : ℕ} (A : M (Fin (n + 1))) {z : ℂ} (hz : A.charpoly.IsRoot z) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin n ⊕ Unit) ℂ) (T : M (Fin n)) (f : Col (Fin n)),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * A * U = border T f z := by
  classical
  let I := Fin n ⊕ Unit
  let k : I := .inr ()
  have eig : Module.End.HasEigenvalue Aᵀ.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', charpoly_transpose]; exact hz
  obtain ⟨v, hv, hn⟩ := eig.exists_hasEigenvector
  have row : v ᵥ* A = z • v := by
    simpa only [Module.End.mem_eigenspace_iff, toLin'_apply, mulVec_transpose] using hv
  -- Use the conjugate of a left eigenvector as the last orthonormal basis vector.
  let w := WithLp.toLp 2 (star v)
  have hw : w ≠ 0 := by simpa [w] using hn
  let y := (‖w‖⁻¹ : ℝ) • w
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have orth : Orthonormal ℂ (({k} : Set I).domRestrict (fun _ ↦ y)) :=
    orthonormal_subsingleton_iff.mpr (fun _ ↦ hy)
  obtain ⟨b, hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp [I])
  let a := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  let U := a.toBasis.toMatrix b.toBasis
  have ul : Uᴴ * U = 1 := a.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have ur : U * Uᴴ = 1 := a.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have col : Uᴴ k = (↑(‖w‖⁻¹) : ℂ) • v := by
    ext i
    change star ((b k).ofLp i) = _
    rw [hb k (Set.mem_singleton k)]
    simp [y, w, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  let D := Uᴴ * A * U
  have drow : D k = z • (1 : M I) k := by
    change (Uᴴ k ᵥ* A) ᵥ* U = _
    have h : Uᴴ k ᵥ* A = z • Uᴴ k := by rw [col, smul_vecMul, row, smul_comm]
    rw [h, smul_vecMul]; exact congrArg (z • ·) (congrFun ul k)
  refine ⟨U, D.toBlocks₁₁, D.toBlocks₁₂, ul, ur, ?_⟩
  apply ext_iff_blocks.mpr
  refine ⟨rfl, rfl, ?_, ?_⟩
  · ext i j; cases i; exact (congrFun drow (.inl j)).trans (by simp [k])
  · ext i j; cases i; cases j; exact (congrFun drow k).trans (by simp [scalar₁, k])

private lemma compress {n : ℕ} (A : M (Fin (n + 1))) (pa : A * Aᴴ * A = A)
    {z : ℂ} (hz : z ≠ 0) (root : A.charpoly.IsRoot z) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin n ⊕ Unit) ℂ) (T : M (Fin n)) (f : Col (Fin n)),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * A * U = border T f z ∧
      A.charpoly = T.charpoly * (X - C z) ∧ T * Tᴴ * T = T ∧ Tᴴ * f = 0 ∧
      fᴴ * f + (scalar₁ z)ᴴ * scalar₁ z = 1 := by
  obtain ⟨U, T, f, ul, ur, eq⟩ := split A root
  have pi : border T f z * (border T f z)ᴴ * border T f z = border T f z := by
    rw [← eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = Uᴴ * (A * (U * Uᴴ) * Aᴴ * (U * Uᴴ) * A) * U := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [ur, pa]
  refine ⟨U, T, f, ul, ur, eq, ?_, peel T f hz pi⟩
  have h := charpoly_mul_comm_of_le (Uᴴ * A) U (by simp)
  rw [eq, char_border, ← Matrix.mul_assoc, ur, Matrix.one_mul] at h
  simpa using h.symm

private lemma nonzero_root {n : ℕ} (p : ℂ[X]) (hn : p.natDegree = n + 2)
    (simple : p.rootMultiplicity 0 = 1) : ∃ z ≠ 0, p.IsRoot z := by
  classical
  have count : p.roots.count 0 = 1 := (count_roots p).trans simple
  have mem : 0 ∈ p.roots := Multiset.count_pos.mp (by omega)
  have h := Multiset.card_erase_add_one mem
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, hn] at h
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (p.roots.erase 0).card by omega)
  refine ⟨z, ?_, isRoot_of_mem_roots (Multiset.mem_of_mem_erase hz)⟩
  rintro rfl
  have pos := Multiset.count_pos.mpr hz
  rw [Multiset.count_erase_self, count] at pos
  omega

private lemma match_border {n : ℕ} (S T W : M (Fin n)) (f g : Col (Fin n)) (z : ℂ)
    (simple : T.charpoly.rootMultiplicity 0 = 1) (unit : Wᴴ * W = 1) (inter : W * S = T * W)
    (hf : Sᴴ * f = 0) (hg : Tᴴ * g = 0) (norm : fᴴ * f = gᴴ * g) :
    ∃ Z : M (Fin n ⊕ Unit), Zᴴ * Z = 1 ∧ Z * border S f z = border T g z * Z := by
  have unit' : W * Wᴴ = 1 := mul_eq_one_comm.mp unit
  have adj : Sᴴ * Wᴴ = Wᴴ * Tᴴ := by simpa using congrArg conjTranspose inter
  have adj' : Tᴴ * W = W * Sᴴ := by
    calc _ = W * (Wᴴ * Tᴴ) * W := by simp [← Matrix.mul_assoc, unit']
         _ = _ := by rw [← adj]; simp [Matrix.mul_assoc, unit]
  have orth : Tᴴ * (W * f) = 0 := by rw [← Matrix.mul_assoc, adj', Matrix.mul_assoc, hf,
    Matrix.mul_zero]
  have norm' : (W * f)ᴴ * (W * f) = gᴴ * g := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, unit, Matrix.one_mul, norm]
  obtain ⟨θ, hθ, eq⟩ := phase T simple (W * f) g orth hg norm'
  -- Multiplying the smaller intertwiner by a phase matches the two border columns.
  let Z := fromBlocks (θ • W) 0 0 (1 : M Unit)
  refine ⟨Z, ?_, ?_⟩
  · have h : θ * conj θ = 1 := (mul_comm ..).trans hθ
    simp [Z, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_smul,
      unit, smul_smul, h]
  · simp [Z, border, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, eq, inter]

private lemma classify (n : ℕ) (A B : M (Fin n)) (pa : A * Aᴴ * A = A) (pb : B * Bᴴ * B = B)
    (sa : A.charpoly.rootMultiplicity 0 = 1) (sb : B.charpoly.rootMultiplicity 0 = 1)
    (cp : A.charpoly = B.charpoly) :
    ∃ W : M (Fin n), Wᴴ * W = 1 ∧ W * A = B * W := by
  induction n with
  | zero => exact ⟨1, by simp, Subsingleton.elim ..⟩
  | succ n ih =>
    cases n with
    | zero =>
      have scal (D : M (Fin 1)) : D = diagonal (fun _ ↦ D 0 0) := by
        ext i j; fin_cases i; fin_cases j; simp
      have val : A 0 0 = B 0 0 := by
        have h := cp; conv_lhs at h => rw [scal A, charpoly_diagonal]
        conv_rhs at h => rw [scal B, charpoly_diagonal]
        simpa using h
      exact ⟨1, by simp, by rw [Matrix.one_mul, Matrix.mul_one, scal A, scal B, val]⟩
    | succ m =>
      obtain ⟨z, hz, root⟩ := nonzero_root (n := m) A.charpoly (by simp) sa
      obtain ⟨U, S, f, ul, ur, ae, ca, ps, hf, nf⟩ := compress A pa hz root
      obtain ⟨V, T, g, vl, vr, be, cb, pt, hg, ng⟩ := compress B pb hz (cp ▸ root)
      have eq : S.charpoly = T.charpoly := mul_right_cancel₀ (X_sub_C_ne_zero z)
        (ca.symm.trans (cp.trans cb))
      have mult (C₀ : M (Fin (m + 1))) :
          (C₀.charpoly * (X - C z)).rootMultiplicity 0 = C₀.charpoly.rootMultiplicity 0 := by
        rw [rootMultiplicity_mul (mul_ne_zero C₀.charpoly_monic.ne_zero (X_sub_C_ne_zero _)),
          rootMultiplicity_eq_zero (p := X - C z) (by simpa [IsRoot.def] using hz), add_zero]
      rw [ca, mult] at sa
      rw [cb, mult] at sb
      obtain ⟨W, unit, inter⟩ := ih S T ps pt sa sb eq
      obtain ⟨Z, zu, zi⟩ := match_border S T W f g z sb unit inter hf hg
        (add_right_cancel (nf.trans ng.symm))
      refine ⟨V * Z * Uᴴ, ?_, ?_⟩
      · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        calc _ = U * (Zᴴ * (Vᴴ * V) * Z) * Uᴴ := by simp only [Matrix.mul_assoc]
             _ = _ := by simp [vl, zu, ur]
      · have h := congrArg (fun D ↦ V * D * Uᴴ) zi
        rw [← ae, ← be] at h
        calc _ = V * (Z * (Uᴴ * A * U)) * Uᴴ := by simp [Matrix.mul_assoc, ur]
             _ = V * ((Vᴴ * B * V) * Z) * Uᴴ := h
             _ = _ := by simp [← Matrix.mul_assoc, vr]

end SimpleZero

/-- **Halmos–McLaughlin unitary equivalence criterion.** Let $A$ and $B$ be complex square
matrices of the same finite size, both partial isometries. Suppose zero has algebraic multiplicity
one for each matrix. Then they are unitarily similar if and only if they have equal characteristic
polynomials, including the multiplicities of all nonzero roots.

Source: P. R. Halmos and J. E. McLaughlin, *Partial Isometries*, Pacific J. Math. 13 (1963),
no. 2, 585–596, [§4, Theorem 4, pp. 589–590](https://doi.org/10.2140/pjm.1963.13.585). -/
public theorem partialIsometry_unitarilySimilar_iff_charpoly {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (pa : A * Aᴴ * A = A) (pb : B * Bᴴ * B = B)
    (sa : A.charpoly.rootMultiplicity 0 = 1) (sb : B.charpoly.rootMultiplicity 0 = 1) :
    (∃ W : unitaryGroup (Fin n) ℂ, W.val * A * W.valᴴ = B) ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨W, rfl⟩
    have unit : W.valᴴ * W.val = 1 := mem_unitaryGroup_iff'.mp W.prop
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, unit, Matrix.one_mul]
  · intro h
    obtain ⟨W, unit, inter⟩ := SimpleZero.classify n A B pa pb sa sb h
    have ur : W * Wᴴ = 1 := mul_eq_one_comm.mp unit
    refine ⟨⟨W, mem_unitaryGroup_iff'.mpr unit⟩, ?_⟩
    change W * A * Wᴴ = B
    rw [inter, Matrix.mul_assoc, ur, Matrix.mul_one]

end Matrix
