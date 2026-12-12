/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SignConditionNumber
import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

/-! # Conditioning of the normal equations -/

@[expose] public section

namespace Matrix

open LinearMap Module Polynomial
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

private theorem eigenvalues_of_sorted_diagonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)
    (b : Basis (Fin n) ℝ E) {d : Fin n → ℝ} (hd : Antitone d)
    (hdiag : S.toMatrix b b = diagonal d) : hS.eigenvalues hn = d := by
  have hroots : S.charpoly.roots = Finset.univ.val.map d := by
    rw [← LinearMap.charpoly_toMatrix _ b, hdiag, charpoly_diagonal,
      roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
  apply List.ofFn_inj.mp
  rw [← hS.sort_roots_charpoly_eq_eigenvalues hn, hroots, Fin.univ_val_map,
    Multiset.map_coe, List.map_ofFn]
  exact List.mergeSort_eq_self _ hd.sortedGE_ofFn.pairwise

-- In an eigenbasis of G = T* T, its own Gram operator has diagonal λᵢ² in decreasing order.
private theorem singularValues_gram {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (i : Fin n) :
    (T.adjoint ∘ₗ T).singularValues i = T.singularValues i ^ 2 := by
  let G := T.adjoint ∘ₗ T
  have hG : G.IsPositive := T.isPositive_adjoint_comp_self
  let b := (hG.isSymmetric.eigenvectorBasis hn).toBasis
  let d := hG.isSymmetric.eigenvalues hn
  have hb : G.toMatrix b b = diagonal d := hG.isSymmetric.toMatrix_eigenvectorBasis hn
  have hdiag : (G.adjoint ∘ₗ G).toMatrix b b = diagonal (fun j => d j ^ 2) := by
    rw [hG.adjoint_eq, LinearMap.toMatrix_comp b b b, hb, diagonal_mul_diagonal]
    simp [sq]
  have hd : Antitone fun j => d j ^ 2 := fun j k hjk =>
    pow_le_pow_left₀ (hG.nonneg_eigenvalues hn k) (hG.isSymmetric.eigenvalues_antitone hn hjk) 2
  rw [show T.adjoint ∘ₗ T = G from rfl, G.singularValues_fin hn,
    eigenvalues_of_sorted_diagonal _ hn b hd hdiag, Real.sqrt_sq (hG.nonneg_eigenvalues hn i),
    T.sq_singularValues_fin hn]

private theorem toEuclideanLin_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  exact toLpLin_mul 2 2 2 _ _

private theorem smallest_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    0 < A.toEuclideanLin.singularValues n ↔ LinearIndependent ℝ A.col := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  rw [← Matrix.mulVec_injective_iff]
  have heq : Function.Injective A.toEuclideanLin ↔ Function.Injective A.mulVec := by
    change Function.Injective (WithLp.toLp 2 ∘ A.mulVec ∘ WithLp.ofLp) ↔ _
    constructor
    · intro h x y hxy
      exact congrArg WithLp.ofLp (h (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y)
        (congrArg (WithLp.toLp 2) hxy))
    · intro h
      exact (WithLp.toLp_injective 2).comp (h.comp (WithLp.ofLp_injective 2))
  rw [← heq, A.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos, hdim]
  exact ⟨fun h i hi => lt_of_lt_of_le h (A.toEuclideanLin.singularValues_antitone (by omega)),
    fun h => h n (Nat.lt_succ_self n)⟩

-- For full column rank, the adjoint of the pseudoinverse is L = A (Aᵀ A)⁻¹.
-- Its Gram matrix is (Aᵀ A)⁻¹, with largest eigenvalue the reciprocal of the smallest of Aᵀ A.
private theorem norm_pseudoinverse {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hA : LinearIndependent ℝ A.col) :
    ‖((Aᵀ * A)⁻¹ * Aᵀ).toEuclideanLin.toContinuousLinearMap‖ =
      (A.toEuclideanLin.singularValues n)⁻¹ := by
  let G := Aᵀ * A
  let L := A * G⁻¹
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  have hsmall := (smallest_pos_iff A).mpr hA
  have hsym : G.IsSymm := isSymm_transpose_mul_self A
  have hsymInv : G⁻¹ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hsym.eq]
  have hG : IsUnit G.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    rw [← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective G.mulVecLin
    rw [← LinearMap.ker_eq_bot]
    rw [show G = Aᵀ * A from rfl, A.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff.mpr hA)
  have hGL : Lᵀ * L = G⁻¹ := by
    change (A * G⁻¹)ᵀ * (A * G⁻¹) = G⁻¹
    rw [transpose_mul, hsymInv, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A, mul_nonsing_inv G hG,
      mul_one]
  have hleft : G⁻¹.toEuclideanLin ∘ₗ G.toEuclideanLin = LinearMap.id := by
    rw [← toLpLin_mul 2 2 2, nonsing_inv_mul G hG, toLpLin_one]
  let T := A.toEuclideanLin
  let hs := T.isSymmetric_adjoint_comp_self
  let b := hs.eigenvectorBasis hn
  let d := hs.eigenvalues hn
  have hd (i : Fin (n + 1)) : 0 < d i := by
    rw [show d i = T.singularValues i ^ 2 from (T.sq_singularValues_fin hn i).symm]
    exact pow_pos (hsmall.trans_le (T.singularValues_antitone (by omega))) _
  have hb (i : Fin (n + 1)) : G.toEuclideanLin (b i) = d i • b i := by
    rw [show G.toEuclideanLin = T.adjoint ∘ₗ T from toEuclideanLin_gram A]
    exact hs.apply_eigenvectorBasis hn i
  let c := b.reindex Fin.revPerm
  let e := fun i : Fin (n + 1) => (d i.rev)⁻¹
  have hL : L.toEuclideanLin.adjoint ∘ₗ L.toEuclideanLin = G⁻¹.toEuclideanLin := by
    rw [← toEuclideanLin_gram, hGL]
  have hc (i : Fin (n + 1)) : G⁻¹.toEuclideanLin (c i) = e i • c i := by
    rw [show c i = b i.rev from b.reindex_apply Fin.revPerm i]
    change G⁻¹.toEuclideanLin (b i.rev) = (d i.rev)⁻¹ • b i.rev
    apply (eq_inv_smul_iff₀ (hd _).ne').mpr
    simpa only [LinearMap.comp_apply, hb, map_smul, LinearMap.id_apply] using
      congrArg (fun f : Module.End ℝ _ => f (b i.rev)) hleft
  have hdiag : (L.toEuclideanLin.adjoint ∘ₗ L.toEuclideanLin).toMatrix c.toBasis c.toBasis =
      diagonal e := by
    rw [hL]
    ext i j
    rw [LinearMap.toMatrix_apply, show c.toBasis j = c j from rfl, hc]
    change c.toBasis.repr (e j • c.toBasis j) i = diagonal e i j
    simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, diagonal_apply]
    split_ifs <;> simp_all
  have he : Antitone e := fun i j hij =>
    inv_anti₀ (hd _) (hs.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij))
  have hσ : L.toEuclideanLin.singularValues 0 = (T.singularValues n)⁻¹ := by
    rw [show (0 : ℕ) = ((0 : Fin (n + 1)) : ℕ) from rfl, L.toEuclideanLin.singularValues_fin hn,
      eigenvalues_of_sorted_diagonal _ hn c.toBasis he hdiag]
    change √((d (Fin.last n))⁻¹) = _
    rw [Real.sqrt_inv, show d (Fin.last n) = T.singularValues n ^ 2 from
      (T.sq_singularValues_fin hn (Fin.last n)).symm, Real.sqrt_sq hsmall.le]
  have hnorm : ‖Lᵀ.toEuclideanLin.toContinuousLinearMap‖ =
      ‖L.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial L, toEuclideanLin_conjTranspose_eq_adjoint]
    exact ContinuousLinearMap.adjoint.norm_map _
  rw [show (Aᵀ * A)⁻¹ * Aᵀ = Lᵀ by change G⁻¹ * Aᵀ = (A * G⁻¹)ᵀ; rw [transpose_mul, hsymInv],
    hnorm, opNorm_eq_singularValues_zero, hσ]

/-- **Condition number of the normal equations.** Let $A$ be a real $m\times n$ matrix with
$m\ge n\ge 1$, and let $s$ and $t$ be its largest and smallest singular values, respectively.
Set $\kappa_2(A)=s/t$ if $t>0$ and $\kappa_2(A)=\infty$ otherwise. The square matrix
$A^{\mathsf T}A$ has condition number $\kappa_2(A)^2$, including the rank-deficient case.
The columns of $A$ are independent exactly when $t>0$; in this case $\kappa_2(A)$ equals
$\|A\|_2\|A^+\|_2$, where $A^+=(A^{\mathsf T}A)^{-1}A^{\mathsf T}$.

Source: T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, §3.2,
Definitions 3.2.2–3.2.3 and Theorem 3.2.4 (<https://fncbook.com/normaleqns>);
§7.3, Theorem 7.3.3 (<https://fncbook.com/svd>). The rectangular result, including rank loss,
is proved here.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §8.1,
(8.8), p. 260 (https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf#page=280), for
nonsingular square matrices. The singular square case uses the same infinity convention. -/
theorem conditionNumber_transpose_mul_self {n k : ℕ}
    (A : Matrix (Fin (n + 1 + k)) (Fin (n + 1)) ℝ) :
    let σ := A.toEuclideanLin.singularValues
    let κ := if σ n = 0 then ⊤ else ENNReal.ofReal (σ 0 / σ n)
    SignConditionNumber.conditionNumber (Aᵀ * A) = κ ^ 2 ∧
      (0 < σ n ↔ LinearIndependent ℝ A.col) ∧
      (LinearIndependent ℝ A.col → κ = ENNReal.ofReal (‖A.toEuclideanLin.toContinuousLinearMap‖ *
        ‖((Aᵀ * A)⁻¹ * Aᵀ).toEuclideanLin.toContinuousLinearMap‖)) := by
  dsimp only
  refine ⟨?_, smallest_pos_iff A, fun h => ?_⟩
  · have hs (j : Fin (n + 1)) :
        (Aᵀ * A).toEuclideanLin.singularValues j = A.toEuclideanLin.singularValues j ^ 2 :=
      toEuclideanLin_gram A ▸ singularValues_gram _ (by simp) j
    have hzero := hs 0
    have hlast := hs (Fin.last n)
    simp only [Fin.val_zero, Fin.val_last] at hzero hlast
    rw [SignConditionNumber.conditionNumber]
    simp only [Nat.add_sub_cancel, hzero, hlast, sq_eq_zero_iff]
    split_ifs with h
    · simp
    · rw [← div_pow, ENNReal.ofReal_pow (div_nonneg (A.toEuclideanLin.singularValues_nonneg _)
        (A.toEuclideanLin.singularValues_nonneg _))]
  · rw [ite_eq_right ((smallest_pos_iff A).mpr h).ne', opNorm_eq_singularValues_zero,
      norm_pseudoinverse A h, div_eq_mul_inv]

end Matrix
