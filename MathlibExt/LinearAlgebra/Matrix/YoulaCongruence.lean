/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Norm
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Youla's canonical form for complex skew-symmetric matrices

A positive singular pair for a nonzero skew-symmetric matrix gives an orthonormal pair on which
the conjugate-linear action has a skew two-by-two block. Repeating this on the orthogonal
complement leaves a zero block. The Gram matrix of the resulting form gives the exact singular
value multiplicities.
-/

public section

open scoped Matrix InnerProductSpace

namespace Matrix
namespace Youla

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def J (c : ℝ) : M 2 := !![0, (c : ℂ); -(c : ℂ), 0]

-- Allow different labels on the two bases while removing or adjoining a two-dimensional block.
private def Cong {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Prop :=
  ∃ (_ : κ ≃ ι) (C : Matrix ι κ ℂ), Cᴴ * C = 1 ∧ A = C * B * Cᵀ

private abbrev Idx (r k : ℕ) := (Fin 2 × Fin r) ⊕ Fin k

private def form {r : ℕ} (k : ℕ) (s : Fin r → ℝ) : Matrix (Idx r k) (Idx r k) ℂ :=
  fromBlocks (blockDiagonal (fun i => J (s i))) 0 0 0

section
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

omit [DecidableEq ι] in
private lemma comp {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {D : Matrix τ τ ℂ}
    (h : Cong A B) (g : Cong B D) : Cong A D := by
  obtain ⟨e, C, hC, rfl⟩ := h
  obtain ⟨f, Q, hQ, rfl⟩ := g
  refine ⟨f.trans e, C * Q, ?_, ?_⟩
  · rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cᴴ C, hC, Matrix.one_mul, hQ]
  · simp only [transpose_mul, Matrix.mul_assoc]

private lemma square_of_cong {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : Cong A B) :
    ∃ (e : κ ≃ ι) (U : unitaryGroup ι ℂ), A = U.val * (B.reindex e e) * U.valᵀ := by
  obtain ⟨e, C, hC, hA⟩ := h
  let U := C.submatrix id e.symm
  have hU : U ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff']; change Uᴴ * U = _
    change Cᴴ.submatrix e.symm (Equiv.refl ι) * C.submatrix (Equiv.refl ι) e.symm = _
    rw [submatrix_mul_equiv, hC, submatrix_one_equiv]
  refine ⟨e, ⟨U, hU⟩, ?_⟩
  change A = C.submatrix id e.symm * B.submatrix e.symm e.symm * Cᵀ.submatrix e.symm id
  rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id, hA]

omit [DecidableEq ι] in
private lemma change_labels {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : Cong A B)
    (e : κ ≃ τ) (B' : Matrix τ τ ℂ) (he : ∀ i j, B' (e i) (e j) = B i j) : Cong A B' := by
  obtain ⟨f, C, hC, hA⟩ := h
  have hb : B' = B.submatrix e.symm e.symm := by ext i j; simpa using he (e.symm i) (e.symm j)
  refine ⟨e.symm.trans f, C.submatrix id e.symm, ?_, ?_⟩
  · change Cᴴ.submatrix e.symm (Equiv.refl ι) * C.submatrix (Equiv.refl ι) e.symm = _
    rw [submatrix_mul_equiv, hC, submatrix_one_equiv]
  · rw [hb]
    change A = C.submatrix id e.symm * B.submatrix e.symm e.symm * Cᵀ.submatrix e.symm id
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id, hA]

omit [DecidableEq ι] in
private lemma add_block (c : ℝ) {B : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (h : Cong B D) :
    Cong (fromBlocks (J c) 0 0 B) (fromBlocks (J c) 0 0 D) := by
  obtain ⟨e, C, hC, rfl⟩ := h
  refine ⟨Equiv.sumCongr (Equiv.refl _) e, fromBlocks (1 : M 2) 0 0 C, ?_, ?_⟩
  · simp [fromBlocks_conjTranspose, fromBlocks_multiply, hC, fromBlocks_one]
  · simp [fromBlocks_transpose, fromBlocks_multiply]

end

-- Put a newly adjoined pair at block index zero and shift all the old block indices by one.
private def joinIndex (r k : ℕ) : Fin 2 ⊕ Idx r k ≃ Idx (r + 1) k where
  toFun := Sum.elim (fun i => .inl (i, 0)) (Sum.elim (fun p => .inl (p.1, p.2.succ)) Sum.inr)
  invFun := Sum.elim (fun p => Fin.cases (.inl p.1) (fun j => .inr (.inl (p.1, j))) p.2)
    (fun z => .inr (.inr z))
  left_inv x := by rcases x with x | ⟨i, j⟩ | z <;> rfl
  right_inv x := by
    rcases x with ⟨i, j⟩ | z
    · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    · rfl

private lemma join_form {r k : ℕ} (s : Fin r → ℝ) (c : ℝ) (i j : Fin 2 ⊕ Idx r k) :
    form k (Fin.cons c s) (joinIndex r k i) (joinIndex r k j) =
      (fromBlocks (J c) 0 0 (form k s)) i j := by
  rcases i with i | ⟨i, a⟩ | i <;> rcases j with j | ⟨j, b⟩ | j <;>
    simp [form, joinIndex, blockDiagonal_apply, Ne.symm (Fin.succ_ne_zero _)]

private lemma zero_form (n : ℕ) : Cong (0 : M n) (form n (Fin.elim0 : Fin 0 → ℝ)) := by
  let e : Idx 0 n ≃ Fin n := Equiv.emptySum _ _
  have h : form n (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    ext i j
    rcases i with ⟨_, a⟩ | i
    · exact a.elim0
    · rcases j with ⟨_, a⟩ | j
      · exact a.elim0
      · rfl
  rw [h]; refine ⟨e, (1 : M n).submatrix id e, ?_, by simp⟩
  change (1 : M n)ᴴ.submatrix e (Equiv.refl _) * (1 : M n).submatrix (Equiv.refl _) e = _
  rw [submatrix_mul_equiv, conjTranspose_one, Matrix.one_mul, submatrix_one_equiv]

private lemma dot_skew {n : ℕ} (A : M n) (h : Aᵀ = -A) (v : Fin n → ℂ) : v ⬝ᵥ (A *ᵥ v) = 0 := by
  have he : v ⬝ᵥ (A *ᵥ v) = -(v ⬝ᵥ (A *ᵥ v)) := by
    calc v ⬝ᵥ (A *ᵥ v) = (v ᵥ* A) ⬝ᵥ v := dotProduct_mulVec ..
      _ = (Aᵀ *ᵥ v) ⬝ᵥ v := by rw [mulVec_transpose]
      _ = _ := by rw [h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linear_combination (norm := ring_nf) he / 2

private lemma col_norm {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (j : Fin n) :
    U.val.col j ⬝ᵥ star (U.val.col j) = 1 := by
  have h := congrArg (fun Z : M n => Z j j) (mem_unitaryGroup_iff'.mp U.2)
  simpa [dotProduct, Matrix.mul_apply, Matrix.star_apply, Matrix.col, mul_comm] using h

-- Each positive singular pair gives two orthogonal columns for the congruence factor.
private lemma pair {n : ℕ} (A : M n) (h : Aᵀ = -A) (hne : A ≠ 0) :
    ∃ (c : ℝ) (f : Fin 2 → E n), 0 < c ∧ Orthonormal ℂ f ∧
      A *ᵥ star (f 0).ofLp = -(c : ℂ) • (f 1).ofLp ∧
      A *ᵥ star (f 1).ofLp = (c : ℂ) • (f 0).ofLp := by
  classical
  obtain ⟨U, V, s, hs, _, _, hsvd⟩ := exists_unitaryGroup_rectangularDiagonal_antitone n n A
  let D := diagonal (fun i => (s i : ℂ))
  have hD : Matrix.of (fun i j : Fin n => if i.val = j.val then (s j : ℂ) else 0) = D := by
    ext i j; by_cases hij : i = j
    · subst j; simp [D]
    · simp [D, hij, Fin.val_ne_of_ne hij]
  rw [hD] at hsvd
  obtain ⟨j, hj⟩ : ∃ j, 0 < s j := by
    by_contra! h0
    have hall : ∀ j, s j = 0 := fun j => le_antisymm (h0 _) (hs _)
    exact hne (by simpa [D, hall] using hsvd)
  let u := U.val.col j
  let v := V.val.col j
  have hDstar : star D = D := by simp [D, star_eq_conjTranspose, diagonal_conjTranspose]
  have he1 : A * V.val = U.val * D := by
    rw [hsvd, mul_assoc, mem_unitaryGroup_iff'.mp V.2, mul_one]
  have he2 : Aᴴ * U.val = V.val * D := by
    rw [← star_eq_conjTranspose, hsvd, star_mul, star_mul, star_star, hDstar]
    simp only [mul_assoc, mem_unitaryGroup_iff'.mp U.2, mul_one]
  have hu : A *ᵥ v = (s j : ℂ) • u := by
    have hh := congrArg (fun Z : M n => Z.col j) he1
    refine hh.trans ?_; funext i; simp [D, u, Matrix.col, Matrix.mul_diagonal, mul_comm]
  have hv : Aᴴ *ᵥ u = (s j : ℂ) • v := by
    have hh := congrArg (fun Z : M n => Z.col j) he2
    refine hh.trans ?_; funext i; simp [D, v, Matrix.col, Matrix.mul_diagonal, mul_comm]
  have hz : u ⬝ᵥ v = 0 := by
    have hh := dot_skew A h v
    rw [hu, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hh
    rw [dotProduct_comm]; exact hh.resolve_left (by exact_mod_cast hj.ne')
  let x : E n := WithLp.toLp 2 u
  let y : E n := WithLp.toLp 2 (star v)
  let f : Fin 2 → E n := ![x, y]
  have hxy : inner ℂ x y = 0 := by
    rw [EuclideanSpace.inner_toLp_toLp, star_dotProduct_star, hz, star_zero]
  have hxx : inner ℂ x x = 1 := col_norm U j
  have hyy : inner ℂ y y = 1 := by
    rw [EuclideanSpace.inner_toLp_toLp, star_star, dotProduct_comm]; exact col_norm V j
  refine ⟨s j, f, hj, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]; intro i k; fin_cases i <;> fin_cases k
    · exact hxx
    · exact hxy
    · exact inner_eq_zero_symm.mp hxy
    · exact hyy
  · change A *ᵥ star u = -(s j : ℂ) • star v
    have hh := congrArg star hv
    rw [star_mulVec, conjTranspose_conjTranspose, ← mulVec_transpose, h, neg_mulVec] at hh
    have hs' : star ((s j : ℂ) • v) = (s j : ℂ) • star v := by ext i; simp [Pi.star_apply]
    rw [hs'] at hh
    simpa using congrArg Neg.neg hh
  · change A *ᵥ star (star v) = _; rwa [star_star]

-- Extend the two columns to an orthonormal basis. The equations for the two columns
-- determine their rows as well, since unitary congruence preserves skew symmetry.
private lemma split_step {m : ℕ} (A : M (m + 2)) (hA : Aᵀ = -A) (c : ℝ)
    (f : Fin 2 → E (m + 2)) (hf : Orthonormal ℂ f)
    (h0 : A *ᵥ star (f 0).ofLp = -(c : ℂ) • (f 1).ofLp)
    (h1 : A *ᵥ star (f 1).ofLp = (c : ℂ) • (f 0).ofLp) :
    ∃ B : M m, Bᵀ = -B ∧ Cong A (fromBlocks (J c) 0 0 B) := by
  classical
  let ι := Fin 2 ⊕ Fin m
  let e : ι ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))
  let iL : Fin 2 → ι := Sum.inl
  let v : ι → E (m + 2) := Sum.elim f (fun _ => 0)
  let g : Fin 2 ≃ Set.range iL := Equiv.ofInjective _ Sum.inl_injective
  have hv : Orthonormal ℂ ((Set.range iL).domRestrict v) := by
    have h : (Set.range iL).domRestrict v = f ∘ g.symm := by
      funext a
      obtain ⟨j, rfl⟩ := g.surjective a
      rw [Function.comp_apply, g.symm_apply_apply]; rfl
    rw [h]; exact hf.comp _ g.symm.injective
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_congr e, Fintype.card_fin])
  have hbf (j : Fin 2) : b (iL j) = f j := hb _ ⟨j, rfl⟩
  let a := EuclideanSpace.basisFun (Fin (m + 2)) ℂ
  let C : Matrix (Fin (m + 2)) ι ℂ := a.toBasis.toMatrix b
  have hCC : C * Cᴴ = 1 := a.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hCC' : Cᴴ * C = 1 := a.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hC (j : ι) : C.col j = (b j).ofLp := rfl
  let D := Cᴴ * A * Cᴴᵀ
  have hD : Dᵀ = -D := by simp [D, transpose_mul, hA, Matrix.mul_assoc]
  let B := D.submatrix Sum.inr Sum.inr
  have hB : Bᵀ = -B := congrArg (fun Z : Matrix ι ι ℂ => Z.submatrix Sum.inr Sum.inr) hD
  have eqcol (j k : Fin 2) (t : ℂ) (hh : A *ᵥ star (f j).ofLp = t • (f k).ofLp) :
      D.col (iL j) = t • (1 : Matrix ι ι ℂ).col (iL k) := by
    have vc : Cᴴᵀ.col (iL j) = star (f j).ofLp := by
      rw [← hbf, ← hC]; rfl
    dsimp only [D]
    rw [← hCC', Matrix.mul_assoc, col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, vc, hh,
      ← hbf, ← hC, Matrix.mulVec_smul, col_mul_eq_mulVec_col]
  have d0 := eqcol 0 1 _ h0
  have d1 := eqcol 1 0 _ h1
  have hd (i : ι) (j : Fin 2) : D i (iL j) = (fromBlocks (J c) 0 0 B) i (iL j) := by
    fin_cases j
    · have hh := congrFun d0 i
      rcases i with i | i
      · fin_cases i <;> simpa [iL, J, Matrix.col, Matrix.one_apply, smul_eq_mul] using hh
      · simpa [iL, J, Matrix.col, Matrix.one_apply] using hh
    · have hh := congrFun d1 i
      rcases i with i | i
      · fin_cases i <;> simpa [iL, J, Matrix.col, Matrix.one_apply, smul_eq_mul] using hh
      · simpa [iL, J, Matrix.col, Matrix.one_apply] using hh
  have heq : D = fromBlocks (J c) 0 0 B := by
    ext i j; cases j with
    | inl j => exact hd i j
    | inr j => cases i with
      | inl i =>
        have h := congrArg (fun Z : Matrix ι ι ℂ => Z (Sum.inr j) (iL i)) hD
        change D (iL i) (Sum.inr j) = -(D (Sum.inr j) (iL i)) at h
        rw [h, hd]; simp [iL]
      | inr i => rfl
  refine ⟨B, hB, e, C, hCC', ?_⟩
  rw [← heq]; change A = C * (Cᴴ * A * Cᴴᵀ) * Cᵀ
  have ht : Cᴴᵀ * Cᵀ = 1 := by rw [← transpose_mul, hCC, transpose_one]
  simp only [Matrix.mul_assoc, ht, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hCC, Matrix.one_mul]

private lemma factor_exists : ∀ n (A : M n), Aᵀ = -A →
    ∃ (r k : ℕ) (s : Fin r → ℝ), (∀ i, 0 < s i) ∧ Cong A (form k s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A ha
    by_cases hz : A = 0
    · subst A; exact ⟨0, n, Fin.elim0, (fun i => i.elim0), zero_form n⟩
    obtain ⟨c, f, hc, hf, h0, h1⟩ := pair A ha hz
    have hn : 2 ≤ n := by simpa using hf.linearIndependent.fintype_card_le_finrank
    match n with
    | 0 | 1 => omega
    | m + 2 =>
      obtain ⟨B, hB, hstep⟩ := split_step A ha c f hf h0 h1
      obtain ⟨r, k, s, hs, hr⟩ := ih m (by omega) B hB
      refine ⟨r + 1, k, Fin.cons c s, ?_, ?_⟩
      · intro j; refine Fin.cases hc (fun i => ?_) j; exact hs i
      · exact change_labels (comp hstep (add_block c hr)) (joinIndex r k) _ (join_form s c)

private def mag {r k : ℕ} (s : Fin r → ℝ) : Idx r k → ℝ :=
  Sum.elim (fun p => s p.2) (fun _ => 0)

private lemma gram_form {r k : ℕ} (s : Fin r → ℝ) :
    (form k s)ᴴ * form k s = diagonal (fun i => ((mag s i : ℂ) ^ 2)) := by
  have hJ (c : ℝ) : (J c)ᴴ * J c = diagonal (fun _ => (c : ℂ) ^ 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, pow_two]
  simp only [form, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, hJ,
    blockDiagonal_diagonal]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [mag, diagonal_apply]

-- Identify the full multiset, not only the distinct positive singular values, from the Gram matrix.
private lemma values {n r k : ℕ} (A : M n) (s : Fin r → ℝ) (hs : ∀ i, 0 < s i)
    (e : Idx r k ≃ Fin n) (U : unitaryGroup (Fin n) ℂ)
    (hA : A = U.val * ((form k s).reindex e e) * U.valᵀ) :
    Finset.univ.val.map (fun i : Fin n => A.toEuclideanLin.singularValues i) =
      Finset.univ.val.map (mag (k := k) s) := by
  let B := form k s
  let D := B.reindex e e
  let T := A.toEuclideanLin
  let G := T.adjoint ∘ₗ T
  have hU := mem_unitaryGroup_iff'.mp U.2
  have hV := mem_unitaryGroup_iff.mp (transpose_mem_unitaryGroup_iff.mpr U.2)
  have he : G = (star A * A).toEuclideanLin := by
    change A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin = _
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; exact (toLpLin_mul_same 2 (star A) A).symm
  have hG : G.charpoly = (Bᴴ * B).charpoly := by
    rw [he, toEuclideanLin_eq_toLin_orthonormal, charpoly_toLin]
    change A = U.val * D * U.valᵀ at hA
    have hgram : star A * A = star U.valᵀ * (star D * D) * U.valᵀ := by
      rw [hA]
      simp only [star_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U.val) U.val, hU, Matrix.one_mul]
    rw [hgram, charpoly_mul_comm, ← Matrix.mul_assoc U.valᵀ, hV, Matrix.one_mul]
    have h : star D * D = (Bᴴ * B).reindex e e := submatrix_mul_equiv Bᴴ B e.symm e.symm e.symm
    rw [h, charpoly_reindex]
  have hr : G.charpoly.roots = Finset.univ.val.map (fun i : Idx r k => (mag s i : ℂ) ^ 2) := by
    have diag_roots {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
        (diagonal d).charpoly.roots = Finset.univ.val.map d := by
      rw [charpoly_diagonal, Polynomial.roots_prod _ _
        (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]; simp
    rw [hG, show Bᴴ * B = _ from gram_form s, diag_roots]
  have hvals := T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace_fin
  have eqs := congrArg (Multiset.map fun z : ℂ => Real.sqrt z.re) (hvals.symm.trans hr)
  have hpos (i : Idx r k) : 0 ≤ mag s i := by cases i with
    | inl p => exact (hs p.2).le
    | inr i => exact le_rfl
  simp only [Multiset.map_map, Function.comp_def] at eqs
  convert eqs using 1
  · congr 1; funext i; exact T.singularValues_fin finrank_euclideanSpace_fin i
  · congr 1; funext i; rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (hpos i)]

private lemma twice_count {n r k : ℕ} (A : M n) (s : Fin r → ℝ)
    (h : Finset.univ.val.map (fun i : Fin n => A.toEuclideanLin.singularValues i) =
      Finset.univ.val.map (mag (k := k) s)) (t : ℝ) :
    (Finset.univ.filter fun i : Fin n => t = A.toEuclideanLin.singularValues i).card =
      2 * (Finset.univ.filter fun j => t = s j).card + (if t = 0 then k else 0) := by
  classical
  have eqs := congrArg (Multiset.count t) h
  simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter] at eqs
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two] at eqs
  have tail : (∑ _ : Fin k, if t = (0 : ℝ) then 1 else 0) = (if t = 0 then k else 0) := by
    split_ifs <;> simp
  simp only [mag, Sum.elim_inl, Sum.elim_inr] at eqs
  rw [Finset.card_filter, Finset.card_filter, two_mul, ← tail]
  exact eqs

end Youla

/-- **Youla's unitary congruence form for complex skew-symmetric matrices.** For $A^T=-A$,
there are a unitary $U$, positive weights $s_1,\ldots,s_r$, and a zero block of size $k$ such
that $A=U D U^T$. Up to labeling the coordinates, $D$ is the direct sum of the zero block and
blocks with first row $(0,s_j)$ and second row $(-s_j,0)$. Every positive singular value occurs
twice per block with that weight, and zero occurs $k$ times among the $n$ singular values.

Source: J. Schliemann, J. I. Cirac, M. Kuś, M. Lewenstein and D. Loss, *Quantum correlations in
two-fermion systems*, Physical Review A 64 (2001), 022303
(https://doi.org/10.1103/PhysRevA.64.022303), read in arXiv:quant-ph/0012094v2, Lemma 1, (2), p. 3
(https://arxiv.org/pdf/quant-ph/0012094v2#page=3). For a nonzero complex antisymmetric matrix
the lemma gives unitary congruence to two-by-two skew blocks and a zero block. The authors
introduce it as a generalization of Theorem 4.3.15 in M. L. Mehta's *Elements of Matrix Theory*,
which was not read. Positive real block weights, the singular-value count including zero, and
the zero matrix in all sizes, including the empty size, are proved here.

See also M. Wimmer, *Algorithm 923: Efficient numerical computation of the Pfaffian for dense
and banded skew-symmetric matrices*, ACM Transactions on Mathematical Software 38 (2012),
article 30. -/
theorem exists_youla_unitary_congruence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᵀ = -A) :
    ∃ (r k : ℕ) (s : Fin r → ℝ) (e : ((Fin 2 × Fin r) ⊕ Fin k) ≃ Fin n)
      (U : unitaryGroup (Fin n) ℂ), (∀ j, 0 < s j) ∧
      A = U.val * (fromBlocks (blockDiagonal fun j => !![(0 : ℂ), (s j : ℂ); -(s j : ℂ), 0])
        0 0 (0 : Matrix (Fin k) (Fin k) ℂ)).reindex e e * U.valᵀ ∧
      ∀ t : ℝ, (Finset.univ.filter fun i : Fin n => t = A.toEuclideanLin.singularValues i).card =
        2 * (Finset.univ.filter fun j => t = s j).card + (if t = 0 then k else 0) := by
  obtain ⟨r, k, s, hs, hc⟩ := Youla.factor_exists n A hA
  obtain ⟨e, U, hU⟩ := Youla.square_of_cong hc
  exact ⟨r, k, s, e, U, hs, hU, Youla.twice_count A s (Youla.values A s hs e U hU)⟩

end Matrix
