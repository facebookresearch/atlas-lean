/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathlibExt.LinearAlgebra.AlmostComplexStructure

/-!
# Eigenvalue pairing in symmetric pencils built from skew matrices

For real skew matrices $A,B$ with $B^2=-I$, every real linear combination of $A^2$ and
$AB+BA$ has even eigenvalue multiplicities. The characteristic polynomial is a monic square.
-/

namespace Matrix.SkewPencil

open Module Module.End Finset Polynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- A nonzero scalar square for a skew operator is negative unless the space is zero.
-- Rescaling gives an almost complex structure, including on repeated eigenspaces.
private theorem even_scalar_square (T : End ℝ E) {c : ℝ} (hne : c ≠ 0)
    (hs : ∀ u v, inner ℝ (T u) v = -inner ℝ u (T v)) (h : ∀ v, T (T v) = c • v) :
    Even (finrank ℝ E) := by
  nontriviality E
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hc := hs v (T v)
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
  have hneg : c < 0 := lt_of_le_of_ne (by
    by_contra! hp
    have := mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hv)); nlinarith [sq_nonneg ‖T v‖]) hne
  let r := Real.sqrt (-c)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = -c := Real.sq_sqrt (by linarith)
  let J : AlmostComplexStructure E := {
    toLinearMap := r⁻¹ • T
    apply_apply' v := by
      change r⁻¹ • T (r⁻¹ • T v) = -v
      rw [map_smul, h, smul_smul, smul_smul, show r⁻¹ * r⁻¹ * c = -1 by
        field_simp [hr.ne']; nlinarith, neg_one_smul] }
  exact J.even_finrank

private theorem even_eig_of_comm (M S : End ℝ E) (μ c : ℝ)
    (hs : ∀ u v, inner ℝ (S u) v = -inner ℝ u (S v)) (hcomm : Commute M S)
    (h : ∀ v ∈ eigenspace M μ, S (S v) = c • v) (hn : c ≠ 0) :
    Even (finrank ℝ (eigenspace M μ)) := by
  let V := eigenspace M μ
  have inv : ∀ v ∈ V, S v ∈ V := by
    intro v hv; apply mem_eigenspace_iff.mpr
    calc M (S v) = S (M v) := LinearMap.congr_fun hcomm.eq v
         _ = _ := by rw [mem_eigenspace_iff.mp hv, map_smul]
  let T := S.restrict inv
  exact even_scalar_square T hn (fun u v => hs u v) (fun v => Subtype.ext (h v v.prop))

private theorem fiber_parity {n : ℕ} (d : Fin n → ℝ) (a : ℝ) (hn : Even n)
    (h : ∀ t ≠ a, Even (univ.filter (fun i => d i = t)).card) :
    ∀ t, Even (univ.filter (fun i => d i = t)).card := by
  classical
  intro t; by_cases e : t = a; swap
  · exact h t e
  subst t
  let U := insert a (univ.image d)
  have htotal : (∑ t ∈ U, (univ.filter fun i => d i = t).card) = n := by
    rw [sum_card_fiberwise_eq_card_filter]; simp [U]
  have hrest : Even (∑ t ∈ U.erase a, (univ.filter fun i => d i = t).card) :=
    even_sum _ fun i hi => h i (ne_of_mem_erase hi)
  have hsplit := sum_erase_add (s := U) (fun t => (univ.filter fun i => d i = t).card)
    (a := a) (mem_insert_self ..)
  rw [htotal] at hsplit; obtain ⟨k, hk⟩ := hn; obtain ⟨l, hl⟩ := hrest
  exact ⟨k - l, by omega⟩

private theorem square_of_even_fibers {n : ℕ} (d : Fin n → ℝ)
    (h : ∀ t, Even (univ.filter (fun i => d i = t)).card) :
    ∃ p : ℝ[X], p.Monic ∧ (∏ i, (X - C (d i))) = p ^ 2 := by
  classical
  let m (t : ℝ) := (univ.filter fun i => d i = t).card
  refine ⟨∏ t ∈ univ.image d, (X - C t) ^ (m t / 2), monic_prod_of_monic _ _
    (fun t _ => (monic_X_sub_C t).pow _), ?_⟩
  rw [Finset.prod_comp (s := univ) (fun t : ℝ => X - C t) d, ← prod_pow]
  apply prod_congr rfl; intro t _; rw [← pow_mul]; congr 1; exact (Nat.div_mul_cancel
    (even_iff_two_dvd.mp (h t))).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℝ
private abbrev pencil (A B : Mat ι) (x y : ℝ) := x • A ^ 2 + y • (A * B + B * A)

private theorem square_identity (A B : Mat ι) (x y : ℝ) (hB : B ^ 2 = -1) :
    (x • A + y • B) ^ 2 = x • pencil A B x y - y ^ 2 • 1 := by
  have hb : B * B = -1 := by simpa [pow_two] using hB
  simp only [pow_two, pencil, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, hb, smul_neg]; module

private theorem symm (A B : Mat ι) (hA : Aᵀ = -A) (hB : Bᵀ = -B) (x y : ℝ) :
    (pencil A B x y).IsHermitian := by
  change (pencil A B x y)ᴴ = _; rw [conjTranspose_eq_transpose_of_trivial]
  simp [pencil, transpose_mul, hA, hB, pow_two, add_comm]

private theorem skew_lin (A : Mat ι) (h : Aᵀ = -A) (u v : EuclideanSpace ℝ ι) :
    inner ℝ (A.toEuclideanLin u) v = -inner ℝ u (A.toEuclideanLin v) := by
  have hd : A.toEuclideanLin.adjoint = -A.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      h, map_neg]
  rw [← LinearMap.adjoint_inner_right, hd, LinearMap.neg_apply, inner_neg_right]

private theorem even_except (A B : Mat ι) (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hb : B ^ 2 = -1)
    (x y : ℝ) : ∃ a : ℝ, ∀ μ ≠ a,
      Even (finrank ℝ (eigenspace (pencil A B x y).toEuclideanLin μ)) := by
  let M := pencil A B x y
  let φ := Matrix.toLpLinAlgEquiv (n := ι) (R := ℝ) 2
  have promote (S : Mat ι) (hs : Sᵀ = -S) (hc : Commute M S) (μ c : ℝ) (hn : c ≠ 0)
      (h : ∀ v ∈ eigenspace (φ M) μ, φ (S ^ 2) v = c • v) :
      Even (finrank ℝ (eigenspace (φ M) μ)) := by
    apply even_eig_of_comm (φ M) (φ S) μ c (skew_lin S hs) (hc.map φ) _ hn
    intro v hv; simpa only [pow_two, map_mul, mul_apply_eq_comp] using h v hv
  by_cases hx : x = 0
  · refine ⟨0, fun μ _ => ?_⟩
    have hc : Commute M B := by
      change pencil A B x y * B = B * pencil A B x y
      rw [hx]; simp only [pencil, zero_smul, zero_add, smul_mul_assoc, mul_smul_comm]; congr 1
      have h₁ : A * (B * B) = (B * B) * A := by rw [← pow_two, hb]; simp
      simpa only [add_mul, mul_add, mul_assoc, add_comm] using congrArg (· + B * (A * B)) h₁
    apply promote B hB hc μ (-1) (by norm_num)
    intro v _; simp [hb, φ]
  · let S := x • A + y • B
    have hid : S ^ 2 = x • M - y ^ 2 • 1 := square_identity A B x y hb
    have hc : Commute M S := by
      have ht : Commute (x • M) S := by
        rw [show x • M = S ^ 2 + y ^ 2 • 1 by rw [hid, sub_add_cancel]]
        exact ((Commute.refl S).pow_left 2).add_left ((Commute.one_left S).smul_left _)
      change M * S = S * M; have hh := ht.eq
      rw [smul_mul_assoc, mul_smul_comm] at hh; exact (smul_right_injective _ hx) hh
    refine ⟨y ^ 2 / x, fun μ hμ => ?_⟩
    have hne : x * μ - y ^ 2 ≠ 0 := by intro e; apply hμ; apply (eq_div_iff hx).mpr; linarith
    apply promote S (by simp [S, hA, hB, add_comm]) hc μ _ hne
    intro v hv; simp only [hid, map_sub, map_smul, map_one, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, mem_eigenspace_iff.mp hv, smul_smul, sub_smul]

-- All but one fibre have already been paired. The last is even because the total size is even.
private theorem finish (M : Mat ι) (hs : M.IsHermitian) (hn : Even (Fintype.card ι)) (a : ℝ)
    (hp : ∀ t ≠ a, Even (finrank ℝ (eigenspace M.toEuclideanLin t))) :
    (∀ t, Even (finrank ℝ (eigenspace M.toEuclideanLin t))) ∧
    ∃ p : ℝ[X], p.Monic ∧ M.charpoly = p ^ 2 ∧ 2 * p.natDegree = Fintype.card ι := by
  classical
  let h := isSymmetric_toEuclideanLin_iff.mpr hs
  have dim : finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let d := h.eigenvalues dim
  have fiber (t : ℝ) : (univ.filter fun i => d i = t).card =
      finrank ℝ (eigenspace M.toEuclideanLin t) := h.card_filter_eigenvalues_eq dim t
  have he := fiber_parity d a hn (fun t ht => (fiber t).symm ▸ hp t ht)
  obtain ⟨p, hm, hsq⟩ := square_of_even_fibers d he
  have hchar : M.charpoly = p ^ 2 := by
    have ht := h.charpoly_eq dim
    have hc : M.toEuclideanLin.charpoly = M.charpoly :=
      M.charpoly_toLin (EuclideanSpace.basisFun ι ℝ).toBasis
    rw [hc] at ht
    exact ht.trans hsq
  refine ⟨fun t => fiber t ▸ he t, p, hm, hchar,?_⟩
  have hdeg := congrArg natDegree hchar
  simpa only [charpoly_natDegree_eq_dim, natDegree_pow] using hdeg.symm

end Matrix.SkewPencil

namespace Matrix

open Module Module.End Polynomial SkewPencil

/-- **Eigenvalue pairing for the square of a real skew-symmetric matrix.** In even size, the
square of a real skew-symmetric matrix has even-dimensional eigenspaces, also at zero. Its
characteristic polynomial is the square of a monic polynomial of half the matrix size.

Source: B. Lawrence, *Burnside graphs, algebras generated by sets of matrices, and the
Kippenhahn conjecture*, [arXiv:1707.06748v3](https://arxiv.org/pdf/1707.06748v3#page=15) (2017),
proof of Lemma 2, pp. 15–16; published in Linear and Multilinear Algebra 67 (2019), 51–69,
[DOI](https://doi.org/10.1080/03081087.2017.1410092). Lawrence pairs the eigenvalues of the skew
square in the block construction.
The standalone formulation, including the zero eigenspace, is proved here. -/
public theorem even_eigenspaces_sq_of_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hs : Sᵀ = -S) (hn : Even (Fintype.card ι)) :
    (∀ μ, Even (finrank ℝ (eigenspace (S ^ 2).toEuclideanLin μ))) ∧
    ∃ p : ℝ[X], p.Monic ∧ (S ^ 2).charpoly = p ^ 2 ∧ 2 * p.natDegree = Fintype.card ι := by
  have hsym : (S ^ 2).IsHermitian := by
    change (S ^ 2)ᴴ = _; rw [conjTranspose_eq_transpose_of_trivial]
    simp [pow_two, hs, transpose_mul]
  refine finish _ hsym hn 0 fun μ hμ => ?_
  let T := S.toEuclideanLin
  have eqn : (S ^ 2).toEuclideanLin = T * T := by rw [pow_two, toLpLin_mul_same]; rfl
  rw [eqn]; apply even_eig_of_comm _ T μ μ (skew_lin S hs) _ _ hμ
  · simp [Commute, SemiconjBy, mul_assoc]
  · intro v hv; exact mem_eigenspace_iff.mp hv

/-- **Square characteristic polynomial of $xA^2+y(AB+BA)$.** Suppose $A,B$ are real
skew-symmetric matrices with $B^2=-I$. For every real $x,y$ the matrix

$$M=xA^2+y(AB+BA)$$

is symmetric, every real eigenspace of $M$ has even dimension, and its characteristic
polynomial is the square of a monic polynomial of half the ambient dimension. This includes
$x=0$, and neither commutativity nor a common block pattern is assumed.

Source: B. Lawrence, *Burnside graphs, algebras generated by sets of matrices, and the
Kippenhahn conjecture*, [arXiv:1707.06748v3](https://arxiv.org/pdf/1707.06748v3#page=15) (2017),
Lemma 2 and its proof, pp. 15–16; published in Linear and Multilinear Algebra 67 (2019), 51–69,
[DOI](https://doi.org/10.1080/03081087.2017.1410092).
Lawrence proves the even multiplicities for a specific block family. The generalization
to arbitrary real skew pairs with $B^2=-I$ is derived here. -/
public theorem skewPencil_even_eigenspaces_charpoly_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hb : B ^ 2 = -1) (x y : ℝ) :
    let M := x • A ^ 2 + y • (A * B + B * A)
    M.IsSymm ∧ (∀ μ, Even (finrank ℝ (eigenspace M.toEuclideanLin μ))) ∧
      ∃ p : ℝ[X], p.Monic ∧ M.charpoly = p ^ 2 ∧ 2 * p.natDegree = Fintype.card ι := by
  have hn : Even (Fintype.card ι) := by
    let J : AlmostComplexStructure (ι → ℝ) := {
      toLinearMap := B.toLin'
      apply_apply' v := by
        have h := congrArg (fun M : Matrix ι ι ℝ => M *ᵥ v) hb
        change B *ᵥ (B *ᵥ v) = -v
        simpa only [pow_two, ← mulVec_mulVec, neg_mulVec, one_mulVec] using h }
    simpa only [Module.finrank_pi] using J.even_finrank
  have hsym := SkewPencil.symm A B hA hB x y
  obtain ⟨a, ha⟩ := even_except A B hA hB hb x y
  refine ⟨?_, finish _ hsym hn a ha⟩
  change (pencil A B x y)ᵀ = _
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hsym

end Matrix
