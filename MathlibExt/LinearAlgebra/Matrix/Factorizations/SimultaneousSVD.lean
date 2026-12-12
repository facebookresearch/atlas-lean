/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block

/-!
# Simultaneous signed singular value decomposition

Two complex rectangular matrices can have common left and right unitary bases with both
coordinate matrices real diagonal, even when their signs cannot simultaneously be made positive.
We use commuting Hermitian dilations to split off one common row and one common column.
-/

public section

namespace Matrix

/-- **Real rectangular diagonal matrix.** A complex $m$-by-$n$ matrix is real diagonal if every
entry is real and entries whose row and column numbers differ are zero. This includes empty sizes,
zero entries, and negative diagonal entries.

Source: R. R. Tucci, *An Introduction to Cartan's KAK Decomposition for QC Programmers*,
[arXiv:quant-ph/0507171v1](https://arxiv.org/pdf/quant-ph/0507171v1#page=5), Theorem 4, p. 5,
uses this form for the theorem attributed there to Eckart and Young [10] (original not read).
Tucci's text is an unpublished preprint; the Lean proof here settles the complex statement. -/
@[expose] def IsRealRectDiagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  (∀ i j, i.val ≠ j.val → A i j = 0) ∧ ∀ i j, (A i j).im = 0

namespace SignedSVD

open Module Module.End
open scoped InnerProductSpace ComplexConjugate

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
private abbrev UMat (n : ℕ) := unitaryGroup (Fin n) ℂ
private abbrev Cross {m n : ℕ} (A B : Mat m n) := A * Bᴴ = B * Aᴴ ∧ Aᴴ * B = Bᴴ * A
private abbrev move {m n : ℕ} (U : UMat m) (V : UMat n) (A : Mat m n) := U.valᴴ * A * V.val

private lemma cancel {n k : ℕ} (U : UMat n) (X : Mat n k) : U.val * (U.valᴴ * X) = X := by
  rw [← Matrix.mul_assoc, show U.val * U.valᴴ = 1 from Unitary.mul_star_self_of_mem U.property,
    Matrix.one_mul]

private lemma cross_move {m n : ℕ} {A B : Mat m n} (h : Cross A B) (U : UMat m) (V : UMat n) :
    Cross (move U V A) (move U V B) := by
  have l := congrArg (fun X : Mat m m ↦ U.valᴴ * X * U.val) h.1
  have r := congrArg (fun X : Mat n n ↦ V.valᴴ * X * V.val) h.2
  constructor
  · simpa only [move, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, cancel]
      using l
  · simpa only [move, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, cancel]
      using r

private def dilation {m n : ℕ} (A : Mat m n) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  fromBlocks 0 A Aᴴ 0

private lemma joint_vector {ι : Type*} [Fintype ι] {M N : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (h : M * N = N * M) (hn : M ≠ 0) :
    ∃ (v : ι → ℂ) (a b : ℝ), v ≠ 0 ∧ a ≠ 0 ∧ M *ᵥ v = (a : ℂ) • v ∧ N *ᵥ v = (b : ℂ) • v := by
  classical
  let X := M.toEuclideanLin
  let Y := N.toEuclideanLin
  have sx : X.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM
  have sy : Y.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hN
  have comm : Commute X Y := by
    apply LinearMap.ext; intro u; apply WithLp.ofLp_injective
    change M *ᵥ (N *ᵥ u.ofLp) = N *ᵥ (M *ᵥ u.ofLp)
    rw [mulVec_mulVec, mulVec_mulVec, h]
  have exist : ∃ (a b : ℂ) (v : EuclideanSpace ℂ ι), v ∈ eigenspace X a ⊓ eigenspace Y b ∧
      X v ≠ 0 := by
    by_contra! bad
    have le : (⨆ a, ⨆ b, eigenspace X a ⊓ eigenspace Y b) ≤ LinearMap.ker X :=
      iSup_le fun a ↦ iSup_le fun b v hv ↦ bad a b v hv
    rw [sx.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute sy comm] at le
    apply hn; apply toEuclideanLin.injective; rw [map_zero]
    exact LinearMap.ker_eq_top.mp (top_unique le)
  obtain ⟨a, b, v, ⟨ha, hb⟩, hx⟩ := exist
  have hv : v ≠ 0 := fun e ↦ hx (by simp [e])
  obtain ⟨r, hr⟩ := RCLike.conj_eq_iff_real.mp
    (sx.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector ⟨ha, hv⟩))
  obtain ⟨s, hs⟩ := RCLike.conj_eq_iff_real.mp
    (sy.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector ⟨hb, hv⟩))
  subst a; subst b
  have ex := mem_eigenspace_iff.mp ha
  have ey := mem_eigenspace_iff.mp hb
  refine ⟨v.ofLp, r, s, fun e ↦ hv ((WithLp.ofLp_injective 2) e), fun e ↦ hx (by simp [ex, e]),
    congrArg WithLp.ofLp ex, congrArg WithLp.ofLp ey⟩

private lemma axes {m n : ℕ} {A B : Mat m n} (h : Cross A B) (hn : A ≠ 0) :
    ∃ (x : Fin m → ℂ) (y : Fin n → ℂ) (a b : ℝ), x ≠ 0 ∧ y ≠ 0 ∧
      A *ᵥ y = (a : ℂ) • x ∧ Aᴴ *ᵥ x = (a : ℂ) • y ∧
      B *ᵥ y = (b : ℂ) • x ∧ Bᴴ *ᵥ x = (b : ℂ) • y := by
  have herm {C : Mat m n} : (dilation C).IsHermitian := by
    change (fromBlocks 0 C Cᴴ 0)ᴴ = _; simp [fromBlocks_conjTranspose, dilation]
  have commute : dilation A * dilation B = dilation B * dilation A := by
    simp [dilation, fromBlocks_multiply, h.1, h.2]
  have ne : dilation A ≠ 0 := fun e ↦ hn (Matrix.ext fun i j ↦
    congrFun (congrFun e (Sum.inl i)) (Sum.inr j))
  obtain ⟨v, a, b, hv, ha, he, hf⟩ := joint_vector herm herm commute ne
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have split {C : Mat m n} {s : ℝ} (hk : dilation C *ᵥ v = (s : ℂ) • v) :
      C *ᵥ y = (s : ℂ) • x ∧ Cᴴ *ᵥ x = (s : ℂ) • y := by
    simp only [dilation, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at hk
    exact ⟨funext fun i ↦ congrFun hk (.inl i), funext fun j ↦ congrFun hk (.inr j)⟩
  obtain ⟨ex, ey⟩ := split he
  obtain ⟨fx, fy⟩ := split hf
  have nz : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨l, r⟩; apply hv; funext i; cases i with
    | inl j => exact congrFun l j
    | inr j => exact congrFun r j
  have an : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have nx : x ≠ 0 := fun l ↦ nz ⟨l,
    (smul_eq_zero.mp (by simpa [l] using ey.symm)).resolve_left an⟩
  have ny : y ≠ 0 := fun r ↦ nz
    ⟨(smul_eq_zero.mp (by simpa [r] using ex.symm)).resolve_left an, r⟩
  exact ⟨x, y, a, b, nx, ny, ex, ey, fx, fy⟩

private lemma unit_first {k : ℕ} (x : Fin (k + 1) → ℂ) (hx : x ≠ 0) :
    ∃ (U : UMat (k + 1)) (r : ℝ), 0 < r ∧ U.val.col 0 = (r : ℂ) • x := by
  let w := WithLp.toLp 2 x
  let r := ‖w‖⁻¹
  have ne : w ≠ 0 := fun he ↦ hx (congrArg WithLp.ofLp he)
  let v := (r : ℂ) • w
  have norm : ‖v‖ = 1 := by
    change ‖(r : ℂ) • w‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ne))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)
  have orth : Orthonormal ℂ (({0} : Set (Fin (k + 1))).domRestrict (fun _ ↦ v)) := by
    rw [orthonormal_iff_ite]; intro i j
    have eq : i = j := Subtype.ext (i.property.trans j.property.symm)
    simp only [eq, ite_true]; change inner ℂ v v = 1; simp [inner_self_eq_norm_sq_to_K, norm]
  obtain ⟨b, hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let std := EuclideanSpace.basisFun (Fin (k + 1)) ℂ
  refine ⟨⟨std.toBasis.toMatrix b.toBasis, std.toMatrix_orthonormalBasis_mem_unitary b⟩,
    r, inv_pos.mpr (norm_pos_iff.mpr ne), ?_⟩
  have c : (std.toBasis.toMatrix b.toBasis).col 0 = (b 0).ofLp := rfl
  exact c.trans (congrArg WithLp.ofLp (hb 0 (Set.mem_singleton 0)))

private def border {m n : ℕ} (a : ℂ) (T : Mat m n) : Mat (m + 1) (n + 1) :=
  of (Fin.cons (Fin.cons a 0) (fun i ↦ Fin.cons 0 (T i)))

private lemma border_mul {m n k : ℕ} (a b : ℂ) (A : Mat m n) (B : Mat n k) :
    border a A * border b B = border (a * b) (A * B) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma border_star {m n : ℕ} (a : ℂ) (A : Mat m n) :
    (border a A)ᴴ = border (star a) Aᴴ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, conjTranspose_apply]

private lemma border_one {n : ℕ} : border 1 (1 : Mat n n) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

private def extendU {n : ℕ} (U : UMat n) : UMat (n + 1) :=
  ⟨border 1 U.val, mem_unitaryGroup_iff.mpr (by
    change border 1 U.val * (border 1 U.val)ᴴ = 1
    rw [border_star, star_one, border_mul, one_mul, show U.val * U.valᴴ = 1 from
      Unitary.mul_star_self_of_mem U.property, border_one])⟩

private lemma col_reduction {m n : ℕ} (U : UMat (m + 1)) (V : UMat (n + 1))
    (C : Mat (m + 1) (n + 1)) {x : Fin (m + 1) → ℂ} {y : Fin (n + 1) → ℂ} {r s : ℝ}
    (rx : U.val.col 0 = (r : ℂ) • x) (sy : V.val.col 0 = (s : ℂ) • y) (hr : r ≠ 0)
    {a : ℝ} (im : C *ᵥ y = (a : ℂ) • x) :
    (move U V C).col 0 = ((s * a / r : ℝ) : ℂ) • Pi.single 0 1 := by
  have ur : U.valᴴ *ᵥ U.val.col 0 = Pi.single 0 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, show U.valᴴ * U.val = 1 from
      Unitary.star_mul_self_of_mem U.property, one_mulVec]
  have im' : C *ᵥ V.val.col 0 = ((s * a / r : ℝ) : ℂ) • U.val.col 0 := by
    rw [sy, rx, mulVec_smul, im, smul_smul, smul_smul]; congr 1
    push_cast; field_simp [hr]
  rw [← mulVec_single_one, move, ← mulVec_mulVec, mulVec_single_one, ← mulVec_mulVec, im',
    mulVec_smul, ur]

private lemma peel {m n : ℕ} {A B : Mat (m + 1) (n + 1)} (h : Cross A B) (hn : A ≠ 0) :
    ∃ (U : UMat (m + 1)) (V : UMat (n + 1)) (a b : ℝ) (C D : Mat m n),
      move U V A = border a C ∧ move U V B = border b D := by
  obtain ⟨x, y, a, b, hx, hy, ax, ay, bx, by'⟩ := axes h hn
  obtain ⟨U, r, hr, hu⟩ := unit_first x hx
  obtain ⟨V, s, hs, hv⟩ := unit_first y hy
  have split {T : Mat (m + 1) (n + 1)} {c : ℝ} (l : T *ᵥ y = (c : ℂ) • x)
      (q : Tᴴ *ᵥ x = (c : ℂ) • y) : ∃ S : Mat m n, move U V T = border (s * c / r : ℝ) S := by
    let M := move U V T
    refine ⟨M.submatrix Fin.succ Fin.succ, ?_⟩
    have col := col_reduction U V T hu hv hr.ne' l
    have row := col_reduction V U Tᴴ hv hu hs.ne' q
    have adj : move V U Tᴴ = Mᴴ := by simp [M, move, conjTranspose_mul, Matrix.mul_assoc]
    rw [adj] at row
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases
    · simpa [border] using congrFun col 0
    · rename_i j; have e := congrFun row j.succ
      change star (M 0 j.succ) = _ at e
      have z : star (M 0 j.succ) = 0 := e.trans (by simp)
      change M 0 j.succ = 0; exact star_eq_zero.mp z
    · rename_i i; simpa [border] using congrFun col i.succ
    · rfl
  obtain ⟨C, c⟩ := split ax ay; obtain ⟨D, d⟩ := split bx by'
  exact ⟨U, V, _, _, C, D, c, d⟩

private lemma diag_border {m n : ℕ} {T : Mat m n} (h : T.IsRealRectDiagonal) (a : ℝ) :
    (border a T).IsRealRectDiagonal := by
  constructor
  · intro i j ne; cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · rfl
    · rfl
    · exact h.1 _ _ (fun eq ↦ ne (congrArg Nat.succ eq))
  · intro i j; cases i using Fin.cases <;> cases j using Fin.cases
    · exact Complex.ofReal_im _
    · rfl
    · rfl
    · exact h.2 _ _

private lemma move_border {m n : ℕ} (U : UMat (m + 1)) (V : UMat (n + 1))
    (X : UMat m) (Y : UMat n) {A : Mat (m + 1) (n + 1)} {B : Mat m n} {c : ℝ}
    (eq : move U V A = border c B) :
    move (U * extendU X) (V * extendU Y) A = border c (move X Y B) := by
  calc _ = (extendU X).valᴴ * move U V A * (extendU Y).val := by
            simp only [move, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
       _ = _ := by rw [eq]; change (border 1 X.val)ᴴ * border c B * border 1 Y.val = _
                   simp only [border_star, border_mul, star_one, one_mul, mul_one]

private lemma decomp {m n : ℕ} (A B : Mat m n) (h : Cross A B) :
    ∃ (U : UMat m) (V : UMat n), (move U V A).IsRealRectDiagonal ∧
      (move U V B).IsRealRectDiagonal := by
  induction m generalizing n with
  | zero =>
    exact ⟨1, 1, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | succ m ih =>
    cases n with
    | zero => exact ⟨1, 1, ⟨fun _ j ↦ j.elim0, fun _ j ↦ j.elim0⟩,
        ⟨fun _ j ↦ j.elim0, fun _ j ↦ j.elim0⟩⟩
    | succ n =>
      by_cases trivial : A = 0 ∧ B = 0
      · obtain ⟨rfl, rfl⟩ := trivial
        refine ⟨1, 1, ?_, ?_⟩ <;> simp [move, IsRealRectDiagonal]
      have step : ∃ (U : UMat (m + 1)) (V : UMat (n + 1)) (a b : ℝ) (C D : Mat m n),
          move U V A = border a C ∧ move U V B = border b D := by
        by_cases az : A = 0
        · obtain ⟨U, V, b, a, D, C, eq₁, eq₂⟩ :=
            peel ⟨h.1.symm, h.2.symm⟩ (fun bz ↦ trivial ⟨az, bz⟩)
          exact ⟨U, V, a, b, C, D, eq₂, eq₁⟩
        · exact peel h az
      obtain ⟨U, V, a, b, C, D, eq₁, eq₂⟩ := step
      obtain ⟨l, r⟩ := cross_move h U V
      simp only [eq₁, eq₂, border_star, border_mul] at l r
      have small : Cross C D := ⟨Matrix.ext fun i j ↦ congrFun (congrFun l i.succ) j.succ,
        Matrix.ext fun i j ↦ congrFun (congrFun r i.succ) j.succ⟩
      obtain ⟨X, Y, c, d⟩ := ih C D small
      exact ⟨U * extendU X, V * extendU Y, (move_border U V X Y eq₁) ▸ diag_border c a,
        (move_border U V X Y eq₂) ▸ diag_border d b⟩

private lemma rect_adjoint {m n : ℕ} {A : Mat m n} (h : A.IsRealRectDiagonal) :
    Aᴴ.IsRealRectDiagonal := by
  constructor
  · intro i j ne; simp [conjTranspose_apply, h.1 j i (Ne.symm ne)]
  · intro i j; simp [conjTranspose_apply, h.2]

private lemma rect_cross {m n : ℕ} {A B : Mat m n}
    (a : A.IsRealRectDiagonal) (b : B.IsRealRectDiagonal) : A * Bᴴ = B * Aᴴ := by
  ext i j; simp only [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro k _
  change A i k * star (B j k) = B i k * star (A j k)
  by_cases hi : i.val = k.val
  · by_cases hj : j.val = k.val
    · have eq : i = j := Fin.ext (hi.trans hj.symm)
      subst j; have ra : star (A i k) = A i k := Complex.conj_eq_iff_im.mpr (a.2 _ _)
      have rb : star (B i k) = B i k := Complex.conj_eq_iff_im.mpr (b.2 _ _)
      rw [ra, rb, mul_comm]
    · simp [a.1 j k hj, b.1 j k hj]
  · simp [a.1 i k hi, b.1 i k hi]

end SignedSVD

open SignedSVD in
/-- **Simultaneous signed singular value decomposition.** For complex $m$-by-$n$ matrices $A,B$,
there exist unitary matrices $U$ of order $m$ and $V$ of order $n$ for which $U^*AV$ and $U^*BV$
are both real rectangular diagonal matrices if and only if $AB^*$ and $A^*B$ are both Hermitian.
Here a rectangular diagonal has zero entries wherever row and column numbers differ, and its
remaining entries are real but need not be nonnegative. There is no rank hypothesis.

Source: stated in R. R. Tucci, *An Introduction to Cartan's KAK Decomposition for QC Programmers*,
[arXiv:quant-ph/0507171v1](https://arxiv.org/pdf/quant-ph/0507171v1#page=5), Theorem 4, p. 5,
attributing the result to C. Eckart and G. Young [10] (original not read). Tucci's text is an
unpublished preprint; the Lean proof here settles the complex statement. The parallel version
over the reals with orthogonal matrices is not asserted here. -/
theorem exists_simultaneous_signed_svd_iff {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (∃ (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin n) ℂ),
      (U.valᴴ * A * V.val).IsRealRectDiagonal ∧ (U.valᴴ * B * V.val).IsRealRectDiagonal) ↔
    (A * Bᴴ).IsHermitian ∧ (Aᴴ * B).IsHermitian := by
  have equiv {C D : Mat m n} : (C * Dᴴ).IsHermitian ∧ (Cᴴ * D).IsHermitian ↔ Cross C D := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, Cross, eq_comm]
  constructor
  · rintro ⟨U, V, a, b⟩; apply equiv.mpr
    have f : Cross (move U V A) (move U V B) := ⟨rect_cross a b, by
      simpa only [conjTranspose_conjTranspose] using rect_cross (rect_adjoint a) (rect_adjoint b)⟩
    have back (C : Mat m n) : move (star U) (star V) (move U V C) = C := by
      change U.valᴴᴴ * (U.valᴴ * C * V.val) * V.valᴴ = C
      rw [conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc, cancel,
        show V.val * V.valᴴ = 1 from Unitary.mul_star_self_of_mem V.property, Matrix.mul_one]
    simpa only [back] using cross_move f (star U) (star V)
  · intro h; exact decomp A B (equiv.mp h)

end Matrix
