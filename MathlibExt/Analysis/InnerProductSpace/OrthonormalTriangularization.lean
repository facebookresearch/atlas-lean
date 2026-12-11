/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Upper-triangular matrices with respect to orthonormal bases

An operator on a finite-dimensional real or complex inner product space has an upper-triangular
matrix with respect to some orthonormal basis if and only if its minimal polynomial is a product
of monic linear factors. Over the complex numbers this always holds, which gives Schur's theorem
for operators.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.OrthonormalTriangularization

open Module Polynomial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

omit [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] in
private theorem aeval_restrict_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) {H : Submodule K V} (hH : ∀ x ∈ H, T x ∈ H) (p : K[X]) (x : H) :
    ((aeval (T.restrict hH) p) x : V) = aeval T p (x : V) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul (aeval (T.restrict hH)) (C a * X ^ n) X,
        map_mul (aeval T) (C a * X ^ n) X, aeval_X, aeval_X, mul_apply_eq_comp,
        mul_apply_eq_comp, ih]
      rfl

omit [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] in
private theorem minpoly_restrict_dvd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) {H : Submodule K V} (hH : ∀ x ∈ H, T x ∈ H) :
    minpoly K (T.restrict hH) ∣ minpoly K T := by
  apply minpoly.dvd
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [aeval_restrict_apply, minpoly.aeval]
  rfl

private theorem isUpperTriangular_toMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (b : OrthonormalBasis ι 𝕜 E) (T : E →ₗ[𝕜] E) :
    (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular ↔
      ∀ i j, j < i → ⟪b i, T (b j)⟫ = 0 := by
  constructor
  · intro h i j hji
    have := h hji
    rwa [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply] at this
  · intro h i j hji
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
    exact h i j hji

/-- Induction on the dimension: an invariant hyperplane containing `range (T - μ)` is split off. -/
private theorem exists_orthonormal_fin_of_splits {n : ℕ} [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (h : (minpoly 𝕜 T).Splits) (hdim : finrank 𝕜 E = n) :
    ∃ v : Fin n → E, Orthonormal 𝕜 v ∧ ∀ i j, j < i → ⟪v i, T (v j)⟫ = 0 := by
  induction n generalizing E with
  | zero => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
      have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hdim]; omega)
      obtain ⟨μ, hμ⟩ :=
        h.exists_eval_eq_zero (minpoly.degree_pos (LinearMap.isIntegral T)).ne'
      have hev : Module.End.HasEigenvalue T μ := Module.End.hasEigenvalue_of_isRoot hμ
      obtain ⟨v₀, hv₀⟩ := hev.exists_hasEigenvector
      set S : E →ₗ[𝕜] E := T - algebraMap 𝕜 (Module.End 𝕜 E) μ with hSdef
      have hS : ∀ x, S x = T x - μ • x := fun x => by
        simp [hSdef, Module.algebraMap_end_apply]
      have hnotinj : ¬ Function.Injective S := by
        intro hinj
        apply hv₀.2
        apply hinj
        rw [map_zero, hS, hv₀.apply_eq_smul, sub_self]
      have hU : LinearMap.range S ≠ ⊤ := fun htop =>
        hnotinj (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop))
      obtain ⟨w, hwU, hw0⟩ : ∃ w ∈ (LinearMap.range S)ᗮ, w ≠ 0 := by
        have hne : (LinearMap.range S)ᗮ ≠ ⊥ := by
          rwa [Ne, Submodule.orthogonal_eq_bot_iff]
        exact Submodule.exists_mem_ne_zero_of_ne_bot hne
      set H : Submodule 𝕜 E := (𝕜 ∙ w)ᗮ with hHdef
      have hH : ∀ x ∈ H, T x ∈ H := by
        intro x hx
        rw [hHdef, Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
        have h1 : ⟪w, S x⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self S x) hwU
        rwa [hS, inner_sub_right, inner_smul_right, hx, mul_zero, sub_zero] at h1
      have hHdim : finrank 𝕜 H = n := by
        have : Fact (finrank 𝕜 E = n + 1) := ⟨hdim⟩
        exact Submodule.finrank_orthogonal_span_singleton hw0
      obtain ⟨v', hv'o, hv't⟩ := ih (T.restrict hH)
        (h.of_dvd (minpoly.ne_zero (LinearMap.isIntegral T)) (minpoly_restrict_dvd T hH)) hHdim
      set u : E := (‖w‖⁻¹ : 𝕜) • w with hudef
      have hu : ‖u‖ = 1 := norm_smul_inv_norm hw0
      have humem : u ∈ 𝕜 ∙ w := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
      have huH : ∀ y ∈ H, ⟪u, y⟫ = 0 := fun y hy =>
        Submodule.inner_right_of_mem_orthogonal humem hy
      let v : Fin (n + 1) → E := fun i => Fin.lastCases (motive := fun _ => E) u
        (fun j => (v' j : E)) i
      have hv_last : v (Fin.last n) = u := Fin.lastCases_last
      have hv_cs : ∀ j : Fin n, v j.castSucc = (v' j : E) := fun j => Fin.lastCases_castSucc j
      refine ⟨v, ?_, ?_⟩
      · classical
        rw [orthonormal_iff_ite]
        intro i j
        induction i using Fin.lastCases with
        | last =>
            induction j using Fin.lastCases with
            | last =>
                rw [hv_last, inner_self_eq_norm_sq_to_K, hu]
                simp
            | cast j =>
                rw [hv_last, hv_cs, huH _ (v' j).2]
                simp [(Fin.castSucc_lt_last j).ne']
        | cast i =>
            induction j using Fin.lastCases with
            | last =>
                rw [hv_last, hv_cs, ← inner_conj_symm, huH _ (v' i).2, map_zero]
                simp [(Fin.castSucc_lt_last i).ne]
            | cast j =>
                rw [hv_cs, hv_cs, ← Submodule.coe_inner, orthonormal_iff_ite.mp hv'o i j]
                simp only [Fin.castSucc_inj]
      · intro i j hji
        induction i using Fin.lastCases with
        | last =>
            induction j using Fin.lastCases with
            | last => exact (lt_irrefl _ hji).elim
            | cast j =>
                rw [hv_last, hv_cs]
                exact huH _ (hH _ (v' j).2)
        | cast i =>
            induction j using Fin.lastCases with
            | last => exact ((Fin.castSucc_lt_last i).not_gt hji).elim
            | cast j =>
                rw [hv_cs, hv_cs]
                have hji' : j < i := Fin.castSucc_lt_castSucc_iff.mp hji
                have := hv't i j hji'
                rwa [Submodule.coe_inner] at this

omit [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] in
private theorem splits_iff_eq_multiset_prod {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) :
    p.Splits ↔ ∃ s : Multiset K, p = (s.map fun a => X - C a).prod := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp h
    refine ⟨m, ?_⟩
    rw [hp.leadingCoeff, C_1, one_mul] at hm
    exact hm
  · rintro ⟨s, rfl⟩
    refine Splits.multisetProd fun f hf => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C a

private theorem exists_orthonormalBasis_of_splits [FiniteDimensional 𝕜 E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (hdim : finrank 𝕜 E = Fintype.card ι) (T : E →ₗ[𝕜] E) (h : (minpoly 𝕜 T).Splits) :
    ∃ b : OrthonormalBasis ι 𝕜 E,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular := by
  obtain ⟨v, hvo, hvt⟩ := exists_orthonormal_fin_of_splits T h rfl
  let e : Fin (finrank 𝕜 E) ≃o ι := Fintype.orderIsoFinOfCardEq ι hdim.symm
  have hwo : Orthonormal 𝕜 (v ∘ e.symm) := hvo.comp _ e.symm.injective
  have hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range (v ∘ e.symm)) :=
    (hwo.linearIndependent.span_eq_top_of_card_eq_finrank' hdim.symm).ge
  refine ⟨OrthonormalBasis.mk hwo hsp, (isUpperTriangular_toMatrix_iff _ T).mpr ?_⟩
  intro i j hji
  rw [OrthonormalBasis.coe_mk]
  exact hvt _ _ (e.symm.lt_iff_lt.mpr hji)

/--
**Upper-triangular matrix with respect to some orthonormal basis.** Let $\mathbb{F}$ be
$\mathbb{R}$ or $\mathbb{C}$, let $V$ be a finite-dimensional inner product space over
$\mathbb{F}$, let $T$ be an operator on $V$, and let $\iota$ be a finite linearly ordered set with
exactly $\dim V$ elements. Then there is an orthonormal basis $(e_i)_{i \in \iota}$ of $V$ in
which the matrix of $T$ is upper triangular (its $(i, j)$ entry is $0$ whenever $j < i$) if and
only if the minimal polynomial of $T$ equals $(z - \lambda_1) \cdots (z - \lambda_m)$ for some
$\lambda_1, \dots, \lambda_m \in \mathbb{F}$, where $m = 0$ is allowed and the empty product is
$1$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.37, p. 203
(https://linear.axler.net/LADR4e.pdf#page=217), for an ordered orthonormal basis. The formulation
with any prescribed finite linearly ordered index set of the right cardinality is derived here
by relabelling.
-/
theorem exists_orthonormalBasis_isUpperTriangular_iff [FiniteDimensional 𝕜 E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (hdim : finrank 𝕜 E = Fintype.card ι) (T : E →ₗ[𝕜] E) :
    (∃ b : OrthonormalBasis ι 𝕜 E,
        (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular) ↔
      ∃ s : Multiset 𝕜, minpoly 𝕜 T = (s.map fun a => X - C a).prod := by
  rw [← splits_iff_eq_multiset_prod (minpoly.monic (LinearMap.isIntegral T))]
  constructor
  · rintro ⟨b, hb⟩
    have hchar : T.charpoly = ∏ i, (X - C (LinearMap.toMatrix b.toBasis b.toBasis T i i)) := by
      rw [← LinearMap.charpoly_toMatrix T b.toBasis, Matrix.charpoly_of_isUpperTriangular _ hb]
    have hsplit : T.charpoly.Splits := by
      rw [hchar]
      exact Splits.prod fun i _ => Splits.X_sub_C _
    exact hsplit.of_dvd (LinearMap.charpoly_monic T).ne_zero (LinearMap.minpoly_dvd_charpoly T)
  · exact exists_orthonormalBasis_of_splits hdim T

/--
**Schur's theorem.** Let $V$ be a finite-dimensional complex inner product space, let $T$ be an
operator on $V$, and let $\iota$ be a finite linearly ordered set with exactly $\dim V$ elements.
Then there is an orthonormal basis $(e_i)_{i \in \iota}$ of $V$ in which the matrix of $T$ is upper
triangular: its $(i, j)$ entry is $0$ whenever $j < i$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.38, p. 204
(https://linear.axler.net/LADR4e.pdf#page=218), for an ordered orthonormal basis over the complex
numbers. The formulation with a prescribed finite linearly ordered index set is derived here
by relabelling.
-/
theorem exists_orthonormalBasis_isUpperTriangular_of_complex
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (hdim : finrank ℂ F = Fintype.card ι) (T : F →ₗ[ℂ] F) :
    ∃ b : OrthonormalBasis ι ℂ F,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular :=
  exists_orthonormalBasis_of_splits hdim T (IsAlgClosed.splits _)

end MathlibExt.Analysis.InnerProductSpace.OrthonormalTriangularization
