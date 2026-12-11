/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Williamson's symplectic normal form

An invertible real skew-adjoint operator has an orthonormal basis of pairs $(u,v)$ on which
$Tu=dv$ and $Tv=-du$. Applying this to $A^{1/2} J A^{1/2}$ gives both the symplectic change of
basis and the positive diagonal of Williamson's form.
-/

open Module Submodule
open scoped Matrix InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Matrix
namespace Williamson

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Start with a unit eigenvector of the symmetric operator -T². Its eigenvalue is ‖Tu‖².
private lemma one_pair (T : E →ₗ[ℝ] E) (hinj : Function.Injective T)
    (sk : ∀ x y, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) (hpos : 0 < finrank ℝ E) :
    ∃ (d : ℝ) (p : Fin 2 → E), 0 < d ∧ Orthonormal ℝ p ∧
      T (p 0) = d • p 1 ∧ T (p 1) = -d • p 0 := by
  let H := -(T ∘ₗ T)
  have hH : H.IsSymmetric := by
    intro x y; change ⟪-(T (T x)), y⟫_ℝ = ⟪x, -(T (T y))⟫_ℝ
    rw [inner_neg_left, inner_neg_right, sk (T x), sk x]; ring
  let i : Fin (finrank ℝ E) := ⟨0, hpos⟩
  let b := hH.eigenvectorBasis rfl
  let u := b i
  have hu : ‖u‖ = 1 := b.orthonormal.norm_eq_one i
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  let c := ‖T u‖
  have hc : 0 < c := norm_pos_iff.mpr fun hz => hu0 (hinj (hz.trans T.map_zero.symm))
  let μ := hH.eigenvalues rfl i
  have he : -(T (T u)) = μ • u := hH.apply_eigenvectorBasis rfl i
  have hμ : c ^ 2 = μ := by
    have h := congrArg (fun v => ⟪u, v⟫_ℝ) he
    rw [inner_neg_right, ← sk u, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h
    exact h
  let v := c⁻¹ • T u
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, c, hc.ne']
  have huv : ⟪u, v⟫_ℝ = 0 := by
    have h := sk u u
    rw [real_inner_comm] at h
    rw [real_inner_smul_right, show ⟪u, T u⟫_ℝ = 0 by linarith, mul_zero]
  refine ⟨c, ![u, v], hc, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]; intro j k; fin_cases j <;> fin_cases k <;>
      simp [hu, hv, huv, inner_eq_zero_symm.mp huv]
  · change T u = c • (c⁻¹ • T u); rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · change T (c⁻¹ • T u) = -c • u
    have hT : T (T u) = -(μ • u) := neg_eq_iff_eq_neg.mp he
    rw [map_smul, hT, ← neg_smul, smul_smul, ← hμ, mul_neg, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]

private lemma pairs (n : ℕ) : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V), finrank ℝ V = 2 * n → Function.Injective T →
    (∀ x y, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) → ∃ (d : Fin n → ℝ) (b : Fin n → Fin 2 → V),
      (∀ i, 0 < d i) ∧ Orthonormal ℝ (fun p : Fin n × Fin 2 => b p.1 p.2) ∧
      ∀ i, T (b i 0) = d i • b i 1 ∧ T (b i 1) = -(d i) • b i 0 := by
  induction n with
  | zero =>
    intro V _ _ _ T _ _ _
    refine ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0), ?_, fun i => i.elim0⟩
    rw [orthonormal_iff_ite]; intro i; exact i.1.elim0
  | succ n ih =>
    intro V _ _ _ T hd hi sk
    obtain ⟨c, p, hc, hp, hu, hv⟩ := one_pair T hi sk (by omega)
    let P := span ℝ (Set.range p)
    have hP : finrank ℝ P = 2 := by simpa [P] using finrank_span_eq_card hp.linearIndependent
    have hmem (j) : p j ∈ P := subset_span ⟨j, rfl⟩
    have inv : ∀ x ∈ P, T x ∈ P := by
      intro x hx; refine span_induction (p := fun x _ => T x ∈ P) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩; fin_cases j
        · exact hu ▸ P.smul_mem c (hmem 1)
        · exact hv ▸ P.smul_mem (-c) (hmem 0)
      · simp
      · intro _ _ _ _ ha hb; rw [map_add]; exact P.add_mem ha hb
      · intro a _ _ ha; rw [map_smul]; exact P.smul_mem a ha
    -- Skew-adjointness preserves the orthogonal complement as well as the plane.
    have inv' (x) (hx : x ∈ Pᗮ) : T x ∈ Pᗮ := by
      intro y hy
      have h := sk y x
      rw [hx _ (inv y hy)] at h
      exact neg_eq_zero.mp h.symm
    let R := T.restrict inv'
    have hi' : Function.Injective R := fun x y h => Subtype.ext (hi (congrArg Subtype.val h))
    have hd' := P.finrank_add_finrank_orthogonal
    obtain ⟨d, b, hpos, ho, he⟩ := ih R (by omega) hi' (fun x y => sk x y)
    let v (j : Fin n) (k : Fin 2) := (b j k : V)
    refine ⟨Fin.cons c d, Fin.cons p v, ?_, ?_, ?_⟩
    · intro i; exact Fin.cases hc hpos i
    · rw [orthonormal_iff_ite]; rintro ⟨i, k⟩ ⟨j, l⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simpa using orthonormal_iff_ite.mp hp k l
        | succ j =>
          have hz : ⟪p k, v j l⟫_ℝ = 0 := (b j l).property _ (hmem k)
          simp [hz, (Fin.succ_ne_zero j).symm]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          have hz : ⟪p l, v i k⟫_ℝ = 0 := (b i k).property _ (hmem l)
          simp [inner_eq_zero_symm.mp hz]
        | succ j => simpa [v, Prod.mk.injEq] using orthonormal_iff_ite.mp ho (i, k) (j, l)
    · intro i; induction i using Fin.cases with
      | zero => exact ⟨hu, hv⟩
      | succ i => exact ⟨congrArg Subtype.val (he i).1, congrArg Subtype.val (he i).2⟩

private abbrev I (n : ℕ) := Fin n ⊕ Fin n
private abbrev M (n : ℕ) := Matrix (I n) (I n) ℝ

private def doubled {n : ℕ} (d : Fin n → ℝ) : M n :=
  fromBlocks (diagonal d) 0 0 (diagonal d)

private def skewDiag {n : ℕ} (d : Fin n → ℝ) : M n := fromBlocks 0 (-diagonal d) (diagonal d) 0

private lemma skew_frame {n : ℕ} (K : M n) (hk : Kᵀ = -K) (hi : IsUnit K) :
    ∃ (U : M n) (d : Fin n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ j, 0 < d j) ∧ Monotone d ∧ K * U = U * skewDiag d := by
  classical
  let T := K.toEuclideanLin
  have inj : Function.Injective T := by
    intro x y he; apply WithLp.ofLp_injective
    exact mulVec_injective_iff_isUnit.mpr hi (congrArg WithLp.ofLp he)
  have sk (x y) : ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ := by
    have hAdj : T.adjoint = -T := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      change toEuclideanLin Kᵀ = _; rw [hk, map_neg]
    rw [← LinearMap.adjoint_inner_right T x y, hAdj, LinearMap.neg_apply, inner_neg_right]
  have sz : finrank ℝ (EuclideanSpace ℝ (I n)) = 2 * n := by
    simp [finrank_euclideanSpace, I, two_mul]
  obtain ⟨d, b, hd, ho, he⟩ := pairs n T sz inj sk
  -- Sort whole pairs together before placing their first and second vectors in separate halves.
  let π := Tuple.sort d
  let t := d ∘ π
  let v : I n → EuclideanSpace ℝ (I n) := Sum.elim (fun i => b (π i) 0) (fun i => b (π i) 1)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [v] using orthonormal_iff_ite.mp ho (π i, 0) (π j, 0)
    · simpa [v] using orthonormal_iff_ite.mp ho (π i, 0) (π j, 1)
    · simpa [v] using orthonormal_iff_ite.mp ho (π i, 1) (π j, 0)
    · simpa [v] using orthonormal_iff_ite.mp ho (π i, 1) (π j, 1)
  let U : M n := Matrix.of (fun i j => v j i)
  have hU : Uᵀ * U = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp horth i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa [Matrix.mul_apply, Matrix.transpose_apply, U, dotProduct, Matrix.one_apply] using h
  refine ⟨U, t, hU, mul_eq_one_comm.mp hU, (fun j => hd _), Tuple.monotone_sort d, ?_⟩
  ext i j
  cases j with
  | inl j =>
    have h := congrArg (fun x : EuclideanSpace ℝ (I n) => x i) (he (π j)).1
    change (K *ᵥ (b (π j) 0).ofLp) i = t j * (b (π j) 1) i at h
    change (K *ᵥ (b (π j) 0).ofLp) i = _
    rw [h]; simp [skewDiag, U, v, Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, mul_comm]
  | inr j =>
    have h := congrArg (fun x : EuclideanSpace ℝ (I n) => x i) (he (π j)).2
    change (K *ᵥ (b (π j) 1).ofLp) i = -(t j) * (b (π j) 0) i at h
    change (K *ᵥ (b (π j) 1).ofLp) i = _
    rw [h]; simp [skewDiag, U, v, Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, mul_comm]

private lemma cancel_pair {n : ℕ} {X Y : M n} (h : X * Y = 1) (Z : M n) : X * (Y * Z) = Z := by
  rw [← mul_assoc, h, one_mul]

end Williamson

open Williamson in
/-- **Williamson's symplectic normal form.** Every real positive definite $2n\times 2n$ matrix $A$
admits a real symplectic matrix $S$ with $S^T A S=\operatorname{diag}(D,D)$, where $D$ is diagonal
with positive entries in nondecreasing order.

Source: R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite matrices*,
J. Math. Phys. 56 (2015), 112201 (https://doi.org/10.1063/1.4935852), read in arXiv:1803.04647v1,
§1, pp. 1–2, (1)–(2) (https://arxiv.org/pdf/1803.04647v1#page=2), for existence and ordering.
The empty-dimensional case is derived here. -/
public theorem exists_williamson_symplectic_normal_form {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hA : A.PosDef) :
    ∃ (S : symplecticGroup (Fin n) ℝ) (d : Fin n → ℝ), (∀ j, 0 < d j) ∧ Monotone d ∧
      S.valᵀ * A * S.val = fromBlocks (diagonal d) 0 0 (diagonal d) := by
  classical
  let H := CFC.sqrt A
  have hH : Hᵀ = H := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hH2 : H * H = A := by simpa [H, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hHi : IsUnit H := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hdet := (isUnit_iff_isUnit_det H).mp hHi
  have hR : H⁻¹ * H = 1 := H.nonsing_inv_mul hdet
  have hR' : H * H⁻¹ = 1 := H.mul_nonsing_inv hdet
  have hRt : H⁻¹ᵀ = H⁻¹ := by rw [transpose_nonsing_inv, hH]
  let J := Matrix.J (Fin n) ℝ
  let K := H * J * H
  have hJ : IsUnit J := (isUnit_iff_isUnit_det J).mpr (isUnit_det_J _ _)
  have hK : Kᵀ = -K := by simp [K, J, J_transpose, hH, mul_assoc]
  obtain ⟨U, d, hU, hU', hd, hmon, he⟩ := skew_frame K hK ((hHi.mul hJ).mul hHi)
  let a (i : Fin n) := Real.sqrt (d i)
  let L := doubled a
  have hLt : Lᵀ = L := by simp [L, doubled]
  have hL2 : L * L = doubled d := by
    simp [L, doubled, diagonal_mul_diagonal, a, Real.mul_self_sqrt (hd _).le]
  have hJL : L * J * L = skewDiag d := by
    simp only [L, J, doubled, skewDiag, Matrix.J, fromBlocks_multiply]
    simp [diagonal_mul_diagonal, a, Real.mul_self_sqrt (hd _).le]
  let S := H⁻¹ * U * L
  have hS : S ∈ symplecticGroup (Fin n) ℝ := by
    apply SymplecticGroup.mem_iff.mpr
    change S * J * Sᵀ = J
    have h1 : U * skewDiag d * Uᵀ = K := by rw [← he, mul_assoc, hU', mul_one]
    calc S * J * Sᵀ = H⁻¹ * (U * (L * J * L) * Uᵀ) * H⁻¹ := by
            simp only [S, Matrix.transpose_mul, hRt, hLt, mul_assoc]
      _ = J := by rw [hJL, h1]; simp only [K, mul_assoc, cancel_pair hR, hR', mul_one]
  refine ⟨⟨S, hS⟩, d, hd, hmon, ?_⟩
  change Sᵀ * A * S = doubled d
  rw [← hH2, ← hL2]
  simp only [S, Matrix.transpose_mul, hRt, hLt, mul_assoc, cancel_pair hR, cancel_pair hR',
    cancel_pair hU]

end Matrix
