/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.TrappedFrame
public import MathlibExt.Geometry.Manifold.Lorentzian.NullVariation
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Quantitative null focusing and focal points for spacelike 2-surfaces

This module combines:
* the local smooth future null normal frame (`TrappedFrame.exists_local_null_normal_variation`),
* parallel transport and the 4D null-frame Ricci trace (`Connection.exists_parallel_transport`,
  `Connection.ricci_null_frame`),
* the 2×2 matrix Raychaudhuri focusing theorem (`Raychaudhuri.exists_det_eq_zero_of_jacobi_matrix`),
* the second variation past a focal point (`NullVariation.mem_chronologicalFuture_of_focal_point`),

to prove the **quantitative null focusing theorem** (`mem_chronologicalFuture_of_neg_expansion`):
in a 4-dimensional spacetime satisfying the null convergence condition `Ric(k, k) ≥ 0`, if an
affinely parametrized maximal future null geodesic `S.maxGeo ⟨ι y₀, k₀⟩` orthogonal to a spacelike
2-surface has initial expansion `θ₀ < 0` and is defined on `[0, b]` with `2 / (-θ₀) < b`, then its
point `(S.maxGeo ⟨ι y₀, k₀⟩ b).proj` lies in the chronological future `I⁺(range ι)`.
-/

@[expose] public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma hasDerivAt_prodMk₂ {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁} {g : ℝ → E₂} {f' : E₁} {g' : E₂}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x ↦ (f x, g x)) (f', g') t :=
  hf.prodMk hg

/-- Local energy uniqueness for a 2D linear Jacobi system `x' = y`, `y' = -R *ᵥ x` on `[a, t₁]`:
if `x t₁ = 0` and `x a ≠ 0`, then `y t₁ ≠ 0`. -/
private lemma deriv_ne_zero_of_local_jacobi {a t₁ : ℝ} (hat : a < t₁)
    {x y : ℝ → Fin 2 → ℝ} {R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hx : ∀ t ∈ Icc a t₁, ∀ i, HasDerivWithinAt (fun r ↦ x r i) (y t i) (Icc a t₁) t)
    (hy : ∀ t ∈ Icc a t₁, ∀ i, HasDerivWithinAt (fun r ↦ y r i) (-(R t *ᵥ x t) i) (Icc a t₁) t)
    (hR : ∀ i j, ContinuousOn (fun r ↦ R r i j) (Icc a t₁))
    (hxt1 : x t₁ = 0) (hxa : x a ≠ 0) : y t₁ ≠ 0 := by
  intro hyt1
  have hR_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a t₁, ∀ i j, |R t i j| ≤ M := by
    have hM (i j : Fin 2) : ∃ C : ℝ, ∀ t ∈ Icc a t₁, |R t i j| ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hR i j)
      exact ⟨C, fun t ht ↦ by simpa [Real.norm_eq_abs] using hC t ht⟩
    choose C hC using hM
    refine ⟨max 0 (max (max (C 0 0) (C 0 1)) (max (C 1 0) (C 1 1))), le_max_left _ _, fun t ht i j ↦
      ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hC 0 0 t ht).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC 0 1 t ht).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC 1 0 t ht).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hC 1 1 t ht).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨M, hM0, hRM⟩ := hR_bd
  let Efun : ℝ → ℝ := fun t ↦ (x t 0) ^ 2 + (x t 1) ^ 2 + (y t 0) ^ 2 + (y t 1) ^ 2
  set K : ℝ := 2 + 4 * M
  have hE_d : ∀ t ∈ Icc a t₁,
      HasDerivWithinAt Efun
        (2 * (x t 0 * y t 0 + x t 1 * y t 1) -
          2 * (y t 0 * (R t *ᵥ x t) 0 + y t 1 * (R t *ᵥ x t) 1)) (Icc a t₁) t := by
    intro t ht
    refine ((((hx t ht 0).pow 2).add ((hx t ht 1).pow 2)).add ((hy t ht 0).pow 2)).add
      ((hy t ht 1).pow 2) |>.congr_deriv ?_
    ring
  have hE_bound : ∀ t ∈ Icc a t₁,
      -(K * Efun t) ≤
        2 * (x t 0 * y t 0 + x t 1 * y t 1) -
          2 * (y t 0 * (R t *ᵥ x t) 0 + y t 1 * (R t *ᵥ x t) 1) := by
    intro t ht
    have hxy0 : -((x t 0) ^ 2 + (y t 0) ^ 2) ≤ 2 * (x t 0 * y t 0) := by
      nlinarith [sq_nonneg (x t 0 + y t 0)]
    have hxy1 : -((x t 1) ^ 2 + (y t 1) ^ 2) ≤ 2 * (x t 1 * y t 1) := by
      nlinarith [sq_nonneg (x t 1 + y t 1)]
    have hterm (i j : Fin 2) : -2 * M * ((y t i) ^ 2 + (x t j) ^ 2) ≤
      -2 * (y t i * (R t i j * x t j)) := by
      have habs : |y t i * (R t i j * x t j)| ≤ M * (|y t i| * |x t j|) := by
        rw [abs_mul, abs_mul]
        have h1 : |R t i j| * |x t j| ≤ M * |x t j| :=
          mul_le_mul_of_nonneg_right (hRM t ht i j) (abs_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (y t i))
        nlinarith
      have hsq : 2 * (|y t i| * |x t j|) ≤ (y t i) ^ 2 + (x t j) ^ 2 := by
        nlinarith [sq_nonneg (|y t i| - |x t j|), sq_abs (y t i), sq_abs (x t j)]
      have hle := le_abs_self (y t i * (R t i j * x t j))
      nlinarith
    have hR0 : (R t *ᵥ x t) 0 = R t 0 0 * x t 0 + R t 0 1 * x t 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hR1 : (R t *ᵥ x t) 1 = R t 1 0 * x t 0 + R t 1 1 * x t 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hR0, hR1]
    dsimp only [Efun, K]
    have h00 := hterm 0 0; have h01 := hterm 0 1; have h10 := hterm 1 0; have h11 := hterm 1 1
    nlinarith [sq_nonneg (x t 0), sq_nonneg (x t 1), sq_nonneg (y t 0), sq_nonneg (y t 1)]
  let F : ℝ → ℝ := fun t ↦ Real.exp (K * t) * Efun t
  have hF_d : ∀ t ∈ Icc a t₁,
      HasDerivWithinAt F
        (Real.exp (K * t) *
          (K * Efun t + (2 * (x t 0 * y t 0 + x t 1 * y t 1) -
            2 * (y t 0 * (R t *ᵥ x t) 0 + y t 1 * (R t *ᵥ x t) 1)))) (Icc a t₁) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * t) * K) (Icc a t₁) t :=
      by
      have h1 : HasDerivAt (fun r ↦ K * r) K t := by simpa using (hasDerivAt_id t).const_mul K
      exact h1.exp.hasDerivWithinAt
    exact (hexp.mul (hE_d t ht)).congr_deriv (by ring)
  have hF_cont : ContinuousOn F (Icc a t₁) := fun t ht ↦ (hF_d t ht).continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (Ioo a t₁) :=
    fun t ht ↦ (hF_d t (Ioo_subset_Icc_self ht)).differentiableWithinAt.mono Ioo_subset_Icc_self
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope F hat hF_cont hF_diff
  have hc_mem : c ∈ Icc a t₁ := Ioo_subset_Icc_self hc
  have hcd : deriv F c = Real.exp (K * c) *
      (K * Efun c + (2 * (x c 0 * y c 0 + x c 1 * y c 1) -
        2 * (y c 0 * (R c *ᵥ x c) 0 + y c 1 * (R c *ᵥ x c) 1))) :=
    ((hF_d c hc_mem).hasDerivAt (Icc_mem_nhds hc.1 hc.2)).deriv
  have hge0 : 0 ≤ deriv F c := by
    rw [hcd]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hE_bound c hc_mem])
  rw [hmv, le_div_iff₀ (sub_pos.mpr hat), zero_mul] at hge0
  have hF_t1 : F t₁ = 0 := by simp [F, Efun, hxt1, hyt1]
  have hE_a : 0 < Efun a := by
    dsimp only [Efun]
    have hne : x a 0 ≠ 0 ∨ x a 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hxa (funext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x a 1), sq_nonneg (y a 0), sq_nonneg (y a 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x a 0), sq_nonneg (y a 0), sq_nonneg (y a 1)]
  have hF_a : 0 < F a := mul_pos (Real.exp_pos _) hE_a
  linarith

/-- Expansion of a tangent vector orthogonal to `k` in a 4D null frame `(e₁, e₂, k, l)`. -/
private lemma eq_nullFrame_expansion [I.Boundaryless] {S : Spacetime I M}
    (hdim : Module.finrank ℝ E = 4) {x : M} {e₁ e₂ k l w : TangentSpace I x}
    (he₁ : S.g x e₁ e₁ = 1) (he₂ : S.g x e₂ e₂ = 1) (he₁₂ : S.g x e₁ e₂ = 0)
    (hkk : S.g x k k = 0) (hll : S.g x l l = 0) (hkl : S.g x k l = -1)
    (he₁k : S.g x e₁ k = 0) (he₂k : S.g x e₂ k = 0)
    (he₁l : S.g x e₁ l = 0) (he₂l : S.g x e₂ l = 0)
    (hwk : S.g x w k = 0) :
    w = S.g x w e₁ • e₁ + S.g x w e₂ • e₂ + (-S.g x w l) • k := by
  let vec : Fin 4 → TangentSpace I x := ![e₁, e₂, k, l]
  let dual : Fin 4 → (TangentSpace I x →ₗ[ℝ] ℝ) :=
    ![(S.g x e₁).toLinearMap, (S.g x e₂).toLinearMap, (-(S.g x l)).toLinearMap,
      (-(S.g x k)).toLinearMap]
  have hdual : ∀ i j : Fin 4, dual i (vec j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vec, dual, he₁, he₂, he₁₂, S.symm x e₂ e₁, hkk, hll, hkl, S.symm x l k,
        he₁k, S.symm x k e₁, he₂k, S.symm x k e₂, he₁l, S.symm x l e₁, he₂l, S.symm x l e₂]
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (dual i) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    simpa [hdual] using h
  have hrank : Module.finrank ℝ (TangentSpace I x) = 4 := by
    have e := (trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
    rw [e.finrank_eq, hdim]
  let b : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hrank])
  have hb_apply (i : Fin 4) : b i = vec i := by simp [b]
  have hb_coord (i : Fin 4) (ξ : TangentSpace I x) : b.coord i ξ = dual i ξ := by
    conv_rhs => rw [← b.sum_repr ξ]
    simp only [map_sum, map_smul, smul_eq_mul, hb_apply, hdual]
    simp
  conv_lhs => rw [← b.sum_repr w]
  simp only [Fin.sum_univ_four]
  change (b.coord 0 w) • b 0 + (b.coord 1 w) • b 1 + (b.coord 2 w) • b 2 + (b.coord 3 w) • b 3 = _
  rw [hb_coord 0, hb_coord 1, hb_coord 2, hb_coord 3, hb_apply 0, hb_apply 1, hb_apply 2,
    hb_apply 3]
  simp [vec, dual, S.symm x e₁ w, S.symm x e₂ w, S.symm x l w, S.symm x k w, hwk]

/-- Continuity of the coordinate curvature expression `r ↦ S.metricInCoord q (α r) (S.curvInCoord q
(α r) (u r) (v r) (w r)) (z r)`
along curves in `(extChartAt I q).target`, proved via finite-basis expansion to avoid higher-order
operator-norm typeclass elaboration. -/
private lemma continuousOn_metricInCoord_curvInCoord [T2Space M] [I.Boundaryless]
  {S : Spacetime I M} {q : M}
    {s : Set ℝ} {α u v w z : ℝ → E}
    (hα : ContinuousOn α s) (hα_tgt : ∀ r ∈ s, α r ∈ (extChartAt I q).target)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) (hw : ContinuousOn w s)
      (hz : ContinuousOn z s) :
    ContinuousOn (fun r ↦
      S.metricInCoord q (α r) (S.curvInCoord q (α r) (u r) (v r) (w r)) (z r)) s := by
  let bas := Module.finBasis ℝ E
  have hΓ_c (a b' : E) : ContinuousOn (fun r ↦ S.christoffel q (α r) a b') s :=
    ((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := a))).clm_apply
      (contDiffOn_const (c := b'))).continuousOn).comp hα hα_tgt
  have hDΓ_c (a b' : E) : ContinuousOn (fun r ↦
    fderiv ℝ (fun z' ↦ S.christoffel q z' a b') (α r)) s :=
    ((((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := a))).clm_apply
      (contDiffOn_const (c :=
        b'))).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target q) le_rfl)).comp hα hα_tgt
  have hΓ_apply {f g : ℝ → E} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
      ContinuousOn (fun r ↦ S.christoffel q (α r) (f r) (g r)) s := by
    have hEq : (fun r ↦ S.christoffel q (α r) (f r) (g r)) =
        fun r ↦ ∑ a, ∑ b', (bas.repr (f r) a * bas.repr (g r) b') •
          S.christoffel q (α r) (bas a) (bas b') := funext fun r ↦ by
      conv_lhs => rw [← bas.sum_repr (f r), ← bas.sum_repr (g r)]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ by rw [mul_comm]
    rw [hEq]
    refine continuousOn_finsetSum Finset.univ fun a _ ↦
      continuousOn_finsetSum Finset.univ fun b' _ ↦ ?_
    exact (((LinearMap.toContinuousLinearMap (bas.coord a)).continuous.comp_continuousOn hf).mul
      ((LinearMap.toContinuousLinearMap (bas.coord b')).continuous.comp_continuousOn hg)).smul
      (hΓ_c (bas a) (bas b'))
  have hDΓ_apply {f g h : ℝ →
    E} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
      ContinuousOn (fun r ↦ fderiv ℝ (fun z' ↦ S.christoffel q z' (g r) (h r)) (α r) (f r)) s := by
    have hEq : EqOn (fun r ↦ fderiv ℝ (fun z' ↦ S.christoffel q z' (g r) (h r)) (α r) (f r))
        (fun r ↦ ∑ a, ∑ b', (bas.repr (g r) a * bas.repr (h r) b') •
          fderiv ℝ (fun z' ↦ S.christoffel q z' (bas a) (bas b')) (α r) (f r)) s := by
      intro r hr
      have hfn : (fun z' ↦ S.christoffel q z' (g r) (h r)) =
          fun z' ↦ ∑ a, ∑ b', (bas.repr (g r) a * bas.repr (h r) b') •
            S.christoffel q z' (bas a) (bas b') := funext fun z' ↦ by
        conv_lhs => rw [← bas.sum_repr (g r), ← bas.sum_repr (h r)]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ by rw [mul_comm]
      have hterm (a b') : HasFDerivAt
          (fun z' ↦ (bas.repr (g r) a * bas.repr (h r) b') • S.christoffel q z' (bas a) (bas b'))
          ((bas.repr (g r) a * bas.repr (h r) b') •
            fderiv ℝ (fun z' ↦ S.christoffel q z' (bas a) (bas b')) (α r)) (α r) :=
        (((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := bas a))).clm_apply
          (contDiffOn_const (c := bas b'))).contDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hα_tgt r hr))).differentiableAt
            (by simp)).hasFDerivAt.const_smul _
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun b' _ ↦ hterm a b'
      dsimp only
      rw [hfn, hsum.fderiv]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply]
    refine ContinuousOn.congr ?_ hEq
    refine continuousOn_finsetSum Finset.univ fun a _ ↦
      continuousOn_finsetSum Finset.univ fun b' _ ↦ ?_
    exact (((LinearMap.toContinuousLinearMap (bas.coord a)).continuous.comp_continuousOn hg).mul
      ((LinearMap.toContinuousLinearMap (bas.coord b')).continuous.comp_continuousOn hh)).smul
      ((hDΓ_c (bas a) (bas b')).clm_apply hf)
  have hcurv : ContinuousOn (fun r ↦ S.curvInCoord q (α r) (u r) (v r) (w r)) s :=
    (((hDΓ_apply hu hv hw).sub (hDΓ_apply hv hu hw)).add (hΓ_apply hu (hΓ_apply hv hw))).sub
      (hΓ_apply hv (hΓ_apply hu hw))
  have hEq_R : (fun r ↦ S.metricInCoord q (α r) (S.curvInCoord q (α r) (u r) (v r) (w r)) (z r)) =
      fun r ↦ ∑ a, ∑ b', (bas.repr (S.curvInCoord q (α r) (u r) (v r) (w r)) a *
        bas.repr (z r) b') * S.metricInCoord q (α r) (bas a) (bas b') := funext fun r ↦ by
    conv_lhs => rw [← bas.sum_repr (S.curvInCoord q (α r) (u r) (v r) (w r)), ← bas.sum_repr (z r)]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
  rw [hEq_R]
  refine continuousOn_finsetSum Finset.univ fun a _ ↦ continuousOn_finsetSum Finset.univ fun b' _ ↦
    ?_
  have h1 := (LinearMap.toContinuousLinearMap (bas.coord a)).continuous.comp_continuousOn hcurv
  have h2 := (LinearMap.toContinuousLinearMap (bas.coord b')).continuous.comp_continuousOn hz
  have h3 : ContinuousOn (fun r ↦ S.metricInCoord q (α r) (bas a) (bas b')) s :=
    ((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas a))).clm_apply
      (contDiffOn_const (c := bas b'))).continuousOn).comp hα hα_tgt
  exact (h1.mul h2).mul h3

set_option maxHeartbeats 400000 in
-- Local Jacobi-field variation and first-focal-point rescaling across charts requires >200k
-- heartbeats.
/-- **Quantitative null focusing theorem for a spacelike 2-surface in a 4D spacetime.**
If `S` is a 4D spacetime satisfying the null convergence condition `S.NullConvergence`,
`ι : N → M` is a spacelike immersion of a boundaryless 2-manifold, `k₀ ∈ T_{ι y₀} M` is a future
null normal with negative expansion `θ₀ := S.expansionOnPair I' ι y₀ K e₁ e₂ < 0`, and the maximal
geodesic `S.maxGeo ⟨ι y₀, k₀⟩` is defined on `[0, b]` with `2 / (-θ₀) < b`, then
`(S.maxGeo ⟨ι y₀, k₀⟩ b).proj ∈ S.chronologicalFuture (Set.range ι)`. -/
theorem mem_chronologicalFuture_of_neg_expansion
    [T2Space M] [I.Boundaryless]
    (S : Spacetime I M)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (hdimM : Module.finrank ℝ E = 4) (hdimN : Module.finrank ℝ E' = 2)
    (hric : S.NullConvergence) {ι : N → M} (hι : S.IsSpacelikeImmersion I' ι)
    {y₀ : N} {k₀ : TangentSpace I (ι y₀)}
    (hk₀_null : S.IsFutureNull (ι y₀) k₀) (hk₀_norm : S.IsNormalAt I' ι y₀ k₀)
    {K : (x : M) → TangentSpace I x} (hK : S.IsNormalExtension I' ι y₀ k₀ K)
    {e₁ e₂ : TangentSpace I' y₀} (hpair : S.IsInducedOrthonormalPair I' ι y₀ e₁ e₂)
    (hθ : S.expansionOnPair I' ι y₀ K e₁ e₂ < 0)
    {b : ℝ} (hb : 2 / (-S.expansionOnPair I' ι y₀ K e₁ e₂) < b)
    (hdom : Icc (0 : ℝ) b ⊆ S.geoDomain ⟨ι y₀, k₀⟩) :
    (S.maxGeo ⟨ι y₀, k₀⟩ b).proj ∈ S.chronologicalFuture (Set.range ι) := by
  have hb_pos : 0 < b := lt_trans (div_pos two_pos (neg_pos.mpr hθ)) hb
  let q₀ : M := ι y₀
  let φ' := extChartAt I' y₀
  let e' := trivializationAt E' (TangentSpace I') y₀
  let φ₀ := extChartAt I q₀
  let e₀ := trivializationAt E (TangentSpace I) q₀
  let F : ℝ × ℝ → N := fun u ↦ φ'.symm (φ' y₀ + u.1 • e'.continuousLinearMapAt ℝ y₀ e₁ +
    u.2 • e'.continuousLinearMapAt ℝ y₀ e₂)
  -- Step 1: Local smooth future null normal frame `(ν, l₀, B₀)` around `y₀`.
  obtain ⟨ρ, ν, l₀, B₀, hρ, hF_sm, hν_sm, hιF_src, hν0, hν_proj, hν_null, hν_norm, hl₀_frame,
      hB0_symm, hB0_tr, hB0_eq⟩ :=
    exists_local_null_normal_variation (S := S) hdimN hι hk₀_null hk₀_norm hK hpair
  let p₀ : TangentBundle I M := ⟨q₀, k₀⟩
  let u₀ : ℝ → TangentBundle I M := S.maxGeo p₀
  let γ₀ : ℝ → M := fun t ↦ (u₀ t).proj
  let T : (t : ℝ) → TangentSpace I (γ₀ t) := fun t ↦ (u₀ t).snd
  have hγ0_0 : γ₀ 0 = q₀ := congrArg TotalSpace.proj (S.maxGeo_zero p₀)
  have hT0_heq : HEq (T 0) k₀ := by
    have h := S.maxGeo_zero p₀
    change HEq (S.maxGeo p₀ 0).snd p₀.snd
    rw [h]
  have hT0 : T 0 = hγ0_0.symm ▸ k₀ := eq_of_heq (by
    have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₂), HEq (h.symm ▸ z) z := by
      rintro _ _ rfl _; exact HEq.rfl
    exact hT0_heq.trans (haux hγ0_0 k₀).symm)
  have hgeo0 : S.IsGeodesicVelocityCurveOn u₀ (Icc 0 b) :=
    (S.isGeodesicVelocityCurveOn_maxGeo p₀).mono hdom
  have hγ₀_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₀ (Icc 0 b) :=
    S.contMDiffOn_proj_of_isGeodesicVelocityCurveOn hb_pos hgeo0
  -- Step 2: Parallel transport `(dι e₁, dι e₂, l₀)` along `γ₀` on `[0, b]` to get a 4D null frame.
  obtain ⟨E₀, hE₀_0, hE₀_par⟩ := S.exists_parallel_transport hb_pos hγ₀_sm
    (hγ0_0.symm ▸ mfderiv I' I ι y₀ e₁)
  obtain ⟨E₁, hE₁_0, hE₁_par⟩ := S.exists_parallel_transport hb_pos hγ₀_sm
    (hγ0_0.symm ▸ mfderiv I' I ι y₀ e₂)
  obtain ⟨L_pt, hL_0, hL_par⟩ := S.exists_parallel_transport hb_pos hγ₀_sm
    (hγ0_0.symm ▸ l₀)
  have hT_par : S.HasCovDerivAlong γ₀ T (fun _ ↦ 0) (Icc 0 b) :=
    hgeo0.hasCovDerivAlong (uniqueDiffOn_Icc hb_pos)
  let E_pt : Fin 2 → (t : ℝ) → TangentSpace I (γ₀ t) := ![E₀, E₁]
  have hE_par (i : Fin 2) : S.HasCovDerivAlong γ₀ (E_pt i) (fun _ ↦ 0) (Icc 0 b) := by
    fin_cases i <;> [exact hE₀_par; exact hE₁_par]
  have hg_tr : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z₁ z₂ : TangentSpace I a₂),
      S.g a₁ (h.symm ▸ z₁) (h.symm ▸ z₂) = S.g a₂ z₁ z₂ := by rintro _ _ rfl _ _; rfl
  have hframe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      S.g (γ₀ t) (E₀ t) (E₀ t) = 1 ∧ S.g (γ₀ t) (E₁ t) (E₁ t) = 1 ∧
      S.g (γ₀ t) (E₀ t) (E₁ t) = 0 ∧ S.g (γ₀ t) (T t) (T t) = 0 ∧
      S.g (γ₀ t) (L_pt t) (L_pt t) = 0 ∧ S.g (γ₀ t) (T t) (L_pt t) = -1 ∧
      S.g (γ₀ t) (E₀ t) (T t) = 0 ∧ S.g (γ₀ t) (E₁ t) (T t) = 0 ∧
      S.g (γ₀ t) (E₀ t) (L_pt t) = 0 ∧ S.g (γ₀ t) (E₁ t) (L_pt t) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [S.g_const_of_parallel hb_pos hE₀_par hE₀_par ht, hE₀_0, hg_tr hγ0_0]; exact hpair.1
    · rw [S.g_const_of_parallel hb_pos hE₁_par hE₁_par ht, hE₁_0, hg_tr hγ0_0]; exact hpair.2.1
    · rw [S.g_const_of_parallel hb_pos hE₀_par hE₁_par ht, hE₀_0, hE₁_0,
        hg_tr hγ0_0]; exact hpair.2.2
    · rw [S.g_const_of_parallel hb_pos hT_par hT_par ht, hT0, hg_tr hγ0_0]; exact hk₀_null.1.2
    · rw [S.g_const_of_parallel hb_pos hL_par hL_par ht, hL_0, hg_tr hγ0_0]; exact hl₀_frame.1
    · rw [S.g_const_of_parallel hb_pos hT_par hL_par ht, hT0, hL_0,
        hg_tr hγ0_0]; exact hl₀_frame.2.1
    · rw [S.g_const_of_parallel hb_pos hE₀_par hT_par ht, hE₀_0, hT0, hg_tr hγ0_0,
        S.symm]; exact hk₀_norm e₁
    · rw [S.g_const_of_parallel hb_pos hE₁_par hT_par ht, hE₁_0, hT0, hg_tr hγ0_0,
        S.symm]; exact hk₀_norm e₂
    · rw [S.g_const_of_parallel hb_pos hE₀_par hL_par ht, hE₀_0, hL_0,
        hg_tr hγ0_0]; exact hl₀_frame.2.2.1
    · rw [S.g_const_of_parallel hb_pos hE₁_par hL_par ht, hE₁_0, hL_0,
        hg_tr hγ0_0]; exact hl₀_frame.2.2.2
  have hT_null (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : S.IsNull (γ₀ t) (T t) := by
    have h0n : S.IsFutureNull (u₀ 0).proj (u₀ 0).snd := by
      have aux : ∀ {a₁ a₂ : TangentBundle I M}, a₁ = a₂ → S.IsFutureNull a₂.proj a₂.snd →
          S.IsFutureNull a₁.proj a₁.snd := by rintro _ _ rfl h; exact h
      exact aux (S.maxGeo_zero p₀) hk₀_null
    exact (S.isFutureNull_of_isGeodesicVelocityCurveOn hb_pos hgeo0 h0n ht).1
  -- Step 3: Tube neighborhood `ball 0 ρ₁ ×ˢ Ut` for `γ_all (u, t) := (S.maxGeo (ν u) t).proj`.
  have hdom_open : IsOpen {p : (ℝ × ℝ) × ℝ | p.1 ∈ Metric.ball (0 : ℝ × ℝ) ρ ∧
    (p.2, ν p.1) ∈ S.geoFlowDomain} := by
    have hcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦
      (p.2, ν p.1)) (Metric.ball (0 : ℝ × ℝ) ρ ×ˢ univ) :=
      continuousOn_snd.prodMk (hν_sm.continuousOn.comp continuousOn_fst (fun p hp ↦ hp.1))
    have hEq : (Metric.ball (0 : ℝ × ℝ) ρ ×ˢ (univ : Set ℝ)) ∩
        (fun p : (ℝ × ℝ) × ℝ ↦ (p.2, ν p.1)) ⁻¹' S.geoFlowDomain =
        {p : (ℝ × ℝ) × ℝ | p.1 ∈ Metric.ball (0 : ℝ × ℝ) ρ ∧ (p.2, ν p.1) ∈ S.geoFlowDomain} := by
      ext p; simp
    rw [← hEq]
    exact hcont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) S.isOpen_geoFlowDomain
  have h0_tube : ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) b ⊆
      {p : (ℝ × ℝ) × ℝ | p.1 ∈ Metric.ball (0 : ℝ × ℝ) ρ ∧ (p.2, ν p.1) ∈ S.geoFlowDomain} := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    rw [mem_singleton_iff] at hu; subst hu
    refine ⟨Metric.mem_ball_self hρ, ?_⟩
    change t ∈ S.geoDomain (ν (0, 0))
    rw [hν0]; exact hdom ht
  obtain ⟨Uu, Ut, hUu_open, hUt_open, h0_Uu, hIcc_Ut, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hdom_open h0_tube
  obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.mp hUu_open (0, 0) (h0_Uu (mem_singleton _))
  have hρ₁_le : Metric.ball ((0 : ℝ), (0 : ℝ)) ρ₁ ⊆ Metric.ball (0 : ℝ × ℝ) ρ := fun u hu ↦ by
    have hp : (u, (0 : ℝ)) ∈ Uu ×ˢ Ut := ⟨hρ₁_sub hu, hIcc_Ut ⟨le_rfl, hb_pos.le⟩⟩
    exact (hprod_sub hp).1
  let γ_all : (ℝ × ℝ) × ℝ → M := fun p ↦ (S.maxGeo (ν p.1) p.2).proj
  have hγ_all_sm : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ γ_all (Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut) := by
    have hfst : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ,
      ℝ × ℝ) ∞ Prod.fst (Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut) := by
      rw [contMDiffOn_iff_contDiffOn]; exact contDiffOn_fst
    have hsnd : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ,
      ℝ) ∞ Prod.snd (Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut) := by
      rw [contMDiffOn_iff_contDiffOn]; exact contDiffOn_snd
    have hpair : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (fun p : (ℝ × ℝ) × ℝ ↦ (p.2, ν p.1)) (Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut) :=
      hsnd.prodMk (hν_sm.comp hfst (fun p hp ↦ hρ₁_le hp.1))
    exact S.contMDiffOn_maxGeo_proj.comp hpair fun p hp ↦ (hprod_sub ⟨hρ₁_sub hp.1, hp.2⟩).2
  -- Define the 2 basis Jacobi fields `J_j t := d_s|_{0} γ_all (s • ev j, t)` along `γ₀`.
  let ev : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  have hγ_all_0 (t : ℝ) : γ_all (0, t) = γ₀ t := by
    dsimp [γ_all, γ₀, u₀]; rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, hν0]
  let J : Fin 2 → (t : ℝ) → TangentSpace I (γ₀ t) := fun j t ↦
    hγ_all_0 t ▸ mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun u ↦ γ_all (u, t)) 0 (ev j)
  -- Define `2×2` screen matrix `A t i j := g(J j t, E_pt i t)`, derivative `A'`, tidal matrix `R`.
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j ↦ S.g (γ₀ t) (J j t) (E_pt i t)
  let A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j ↦ derivWithin (fun r ↦ A r i j) (Icc 0 b) t
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j ↦
    S.g (γ₀ t) (S.connection.extendCurvature (γ₀ t) (E_pt j t) (T t) (T t)) (E_pt i t)
  -- Identify `J j 0 = hγ0_0.symm ▸ mfderiv I' I ι y₀ (if j = 0 then e₁ else e₂)` in chart `q₀`.
  have hJ0_val : ∀ j : Fin 2, J j 0 = hγ0_0.symm ▸ mfderiv I' I ι y₀ (if j = 0 then e₁ else e₂) :=
    by
    intro j
    have hq₀_src : q₀ ∈ (chartAt H q₀).source := mem_chart_source H q₀
    have hq₀_base : q₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀
    have hF0 : F 0 = y₀ := by
      dsimp only [F]; change φ'.symm (φ' y₀ + (0 : ℝ) • _ + (0 : ℝ) • _) = y₀
      rw [zero_smul, zero_smul, add_zero, add_zero, extChartAt_to_inv (I := I') y₀]
    have hEq0 : (fun u ↦ φ₀ (γ_all (u, 0))) =ᶠ[𝓝 (0 : ℝ × ℝ)] fun u ↦ φ₀ (ι (F u)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)] with u hu
      dsimp only [γ_all]; rw [S.maxGeo_zero, hν_proj u hu]
    have hφ₀_md : HasMFDerivAt I 𝓘(ℝ, E) φ₀ q₀ (e₀.continuousLinearMapAt ℝ q₀) := by
      refine (hasMFDerivAt_extChartAt (I := I) hq₀_src).congr_mfderiv ?_
      ext z
      rw [mfderiv_chartAt_eq_tangentCoordChange hq₀_src,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq₀_src]
    have hγu_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun u ↦ γ_all (u, 0)) (0 : ℝ × ℝ) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (fun u : ℝ × ℝ ↦ (u, (0 : ℝ))) 0 :=
        contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
      have hmem0 : ((0 : ℝ × ℝ), (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut :=
        ⟨Metric.mem_ball_self hρ₁, hIcc_Ut ⟨le_rfl, hb_pos.le⟩⟩
      exact (ContMDiffAt.comp (g := γ_all) (f := fun u : ℝ × ℝ ↦ (u, (0 : ℝ))) (0 : ℝ × ℝ)
        (hγ_all_sm.contMDiffAt ((Metric.isOpen_ball.prod hUt_open).mem_nhds hmem0))
          h1).mdifferentiableAt
        (by simp)
    have hpt0 : γ_all (0, 0) = q₀ := (hγ_all_0 0).trans hγ0_0
    have hlhs : fderiv ℝ (fun u ↦ φ₀ (γ_all (u, 0))) 0 (ev j) =
        e₀.continuousLinearMapAt ℝ q₀ (hγ0_0 ▸ J j 0) := by
      have hφ₀_pt : HasMFDerivAt I 𝓘(ℝ,
        E) φ₀ (γ_all (0, 0)) (e₀.continuousLinearMapAt ℝ (γ_all (0, 0))) := by
        rw [hpt0]; exact hφ₀_md
      have hcomp := hφ₀_pt.comp (0 : ℝ × ℝ) hγu_md.hasMFDerivAt
      have hmf := hcomp.mfderiv
      rw [mfderiv_eq_fderiv] at hmf
      have h1 : fderiv ℝ (fun u ↦ φ₀ (γ_all (u, 0))) 0 (ev j) =
          e₀.continuousLinearMapAt ℝ (γ_all (0, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun u ↦
            γ_all (u, 0)) 0 (ev j)) :=
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] E ↦ L (ev j)) hmf
      rw [h1]
      dsimp only [J]
      have haux : ∀ {a₁ a₂ a₃ : M} (h1 : a₁ = a₂) (h2 : a₂ = a₃) (z : TangentSpace I a₁),
          e₀.continuousLinearMapAt ℝ a₁ z = e₀.continuousLinearMapAt ℝ a₃ (h2 ▸ h1 ▸ z) := by
        rintro _ _ _ rfl rfl _; rfl
      exact haux (hγ_all_0 0) hγ0_0 _
    have hrhs : fderiv ℝ (fun u ↦ φ₀ (ι (F u))) 0 (ev j) =
        e₀.continuousLinearMapAt ℝ q₀ (mfderiv I' I ι y₀ (if j = 0 then e₁ else e₂)) := by
      let L_aff : ℝ × ℝ → E' := fun u ↦ φ' y₀ + u.1 • e'.continuousLinearMapAt ℝ y₀ e₁ +
        u.2 • e'.continuousLinearMapAt ℝ y₀ e₂
      have hL0 : L_aff 0 = φ' y₀ := by change φ' y₀ + (0 : ℝ) • _ + (0 : ℝ) • _ = φ' y₀; simp
      have hL_fderiv : HasFDerivAt L_aff
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e'.continuousLinearMapAt ℝ y₀ e₁) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e'.continuousLinearMapAt ℝ y₀ e₂))
              (0 : ℝ × ℝ) := by
        have h1 : HasFDerivAt (fun u : ℝ × ℝ ↦ φ' y₀ + u.1 • e'.continuousLinearMapAt ℝ y₀ e₁)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e'.continuousLinearMapAt ℝ y₀ e₁))
              (0 : ℝ × ℝ) :=
          ((hasFDerivAt_const (𝕜 := ℝ) (φ' y₀) (0 : ℝ × ℝ)).add
            ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p :=
              (0 : ℝ × ℝ))).smul_const _)).congr_fderiv
            (zero_add _)
        have h2 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2 • e'.continuousLinearMapAt ℝ y₀ e₂)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e'.continuousLinearMapAt ℝ y₀ e₂))
              (0 : ℝ × ℝ) :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0 : ℝ × ℝ))).smul_const _
        exact h1.add h2
      have hsrc' : y₀ ∈ (chartAt H' y₀).source := mem_chart_source H' y₀
      have hbase' : y₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
      have hsym_mf : HasMFDerivAt 𝓘(ℝ, E') I' φ'.symm (φ' y₀) (e'.symmL ℝ y₀) := by
        have h1 := (((contMDiffOn_extChartAt_symm (I := I') (n := ∞) (x := y₀)).contMDiffAt
          ((isOpen_extChartAt_target (I := I') y₀).mem_nhds (mem_extChartAt_target (I :=
            I') y₀))).mdifferentiableAt
          (by simp)).hasMFDerivAt
        have hφ'_md : HasMFDerivAt I' 𝓘(ℝ, E') φ' y₀ (e'.continuousLinearMapAt ℝ y₀) := by
          refine (hasMFDerivAt_extChartAt (I := I') hsrc').congr_mfderiv ?_
          ext z
          rw [mfderiv_chartAt_eq_tangentCoordChange hsrc',
            TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc']
        have hcomp' := (by rwa [extChartAt_to_inv (I := I') y₀] : HasMFDerivAt I' 𝓘(ℝ, E') φ'
          (φ'.symm (φ' y₀)) (e'.continuousLinearMapAt ℝ y₀)).comp (φ' y₀) h1
        have hid : id =ᶠ[𝓝 (φ' y₀)] (φ' ∘ φ'.symm) :=
          Filter.eventually_of_mem ((isOpen_extChartAt_target (I := I') y₀).mem_nhds
            (mem_extChartAt_target (I := I') y₀)) fun z hz ↦ (φ'.right_inv hz).symm
        have hEq' : (e'.continuousLinearMapAt ℝ y₀).comp (mfderiv 𝓘(ℝ, E') I' φ'.symm (φ' y₀)) =
            ContinuousLinearMap.id ℝ E' :=
          (hcomp'.congr_of_eventuallyEq hid).mfderiv.symm.trans
            (hasMFDerivAt_id (I := 𝓘(ℝ, E')) (φ' y₀)).mfderiv
        have hsym_id : ∀ v : TangentSpace I' y₀,
          e'.symmL ℝ y₀ (e'.continuousLinearMapAt ℝ y₀ v) = v := fun v ↦ by
          rw [Trivialization.symmL_apply e' hbase', e'.continuousLinearMapAt_apply_of_mem ℝ hbase']
          exact e'.symm_apply_apply_mk hbase' v
        refine h1.congr_mfderiv ?_
        ext z
        have hz := congrArg (fun L : E' →L[ℝ] E' ↦ L z) hEq'
        have h2 := congrArg (e'.symmL ℝ y₀) hz
        change e'.symmL ℝ y₀ (e'.continuousLinearMapAt ℝ y₀ (mfderiv 𝓘(ℝ,
          E') I' φ'.symm (φ' y₀) z)) =
          e'.symmL ℝ y₀ z at h2
        exact (hsym_id _).symm.trans h2
      have hι_md : HasMFDerivAt I' I ι y₀ (mfderiv I' I ι y₀) :=
        (hι.1 y₀).mdifferentiableAt (by simp) |>.hasMFDerivAt
      have hmap_md : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E) (fun x ↦ φ₀ (ι (φ'.symm x))) (φ' y₀)
          ((e₀.continuousLinearMapAt ℝ q₀).comp ((mfderiv I' I ι y₀).comp (e'.symmL ℝ y₀))) := by
        have hι_sym : HasMFDerivAt I' I ι (φ'.symm (φ' y₀)) (mfderiv I' I ι (φ'.symm (φ' y₀))) :=
          (hι.1 _).mdifferentiableAt (by simp) |>.hasMFDerivAt
        have hφ₀_sym : HasMFDerivAt I 𝓘(ℝ, E) φ₀ (ι (φ'.symm (φ' y₀)))
            (e₀.continuousLinearMapAt ℝ (ι (φ'.symm (φ' y₀)))) := by
          rw [extChartAt_to_inv (I := I') y₀]; exact hφ₀_md
        have hcomp0 := hφ₀_sym.comp (φ' y₀) (hι_sym.comp (φ' y₀) hsym_mf)
        refine hcomp0.congr_mfderiv ?_
        rw [extChartAt_to_inv (I := I') y₀]; rfl
      have hmap_fd : HasFDerivAt (fun x ↦ φ₀ (ι (φ'.symm x)))
          ((e₀.continuousLinearMapAt ℝ q₀).comp ((mfderiv I' I ι y₀).comp (e'.symmL ℝ y₀)))
            (L_aff 0) := by
        rw [hL0]; exact hasMFDerivAt_iff_hasFDerivAt.mp hmap_md
      have hcomp_fd : HasFDerivAt (fun u ↦ φ₀ (ι (F u)))
          (((e₀.continuousLinearMapAt ℝ q₀).comp ((mfderiv I' I ι y₀).comp (e'.symmL ℝ y₀))).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e'.continuousLinearMapAt ℝ y₀ e₁) +
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e'.continuousLinearMapAt ℝ y₀ e₂)))
                (0 : ℝ × ℝ) :=
        hmap_fd.comp (0 : ℝ × ℝ) hL_fderiv
      rw [hcomp_fd.fderiv]
      have hinv' (w : TangentSpace I' y₀) : e'.symmL ℝ y₀ (e'.continuousLinearMapAt ℝ y₀ w) = w :=
        by
        rw [Trivialization.symmL_apply e' hbase', e'.continuousLinearMapAt_apply_of_mem ℝ hbase']
        exact e'.symm_apply_apply_mk hbase' w
      fin_cases j <;> dsimp only
      · change e₀.continuousLinearMapAt ℝ q₀ (mfderiv I' I ι y₀ (e'.symmL ℝ y₀
          ((1 : ℝ) • e'.continuousLinearMapAt ℝ y₀ e₁ +
            (0 : ℝ) • e'.continuousLinearMapAt ℝ y₀ e₂))) = _
        rw [one_smul, zero_smul, add_zero, hinv']; rfl
      · change e₀.continuousLinearMapAt ℝ q₀ (mfderiv I' I ι y₀ (e'.symmL ℝ y₀
          ((0 : ℝ) • e'.continuousLinearMapAt ℝ y₀ e₁ +
            (1 : ℝ) • e'.continuousLinearMapAt ℝ y₀ e₂))) = _
        rw [zero_smul, one_smul, zero_add, hinv']; rfl
    have heq_e : e₀.continuousLinearMapAt ℝ q₀ (hγ0_0 ▸ J j 0) =
        e₀.continuousLinearMapAt ℝ q₀ (mfderiv I' I ι y₀ (if j = 0 then e₁ else e₂)) := by
      rw [← hlhs, hEq0.fderiv_eq, hrhs]
    have hinj := (e₀.continuousLinearEquivAt ℝ q₀ hq₀_base).injective
    have heq_q₀ : (hγ0_0 ▸ J j 0 : TangentSpace I q₀) =
      mfderiv I' I ι y₀ (if j = 0 then e₁ else e₂) :=
      hinj (by simpa [Trivialization.coe_continuousLinearEquivAt_eq e₀ hq₀_base] using heq_e)
    have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z₁ : TangentSpace I a₁) (z₂ : TangentSpace I a₂),
        (h ▸ z₁) = z₂ → z₁ = (h.symm ▸ z₂) := by rintro _ _ rfl _ _ rfl; rfl
    exact haux hγ0_0 (J j 0) (mfderiv I' I ι y₀ (if j = 0 then e₁ else e₂)) heq_q₀
  -- Step 4: Local chart Jacobi analysis at ANY `t₀ ∈ Icc 0 b`.
  have hlocal_chart : ∀ t₀ ∈ Icc (0 : ℝ) b,
      let q := γ₀ t₀
      let φ := extChartAt I q
      let e := trivializationAt E (TangentSpace I) q
      ∃ r_t > 0,
        (∀ r ∈ Metric.ball t₀ r_t ∩ Icc 0 b, γ₀ r ∈ (chartAt H q).source) ∧
        (∀ j : Fin 2, HasDerivWithinAt (fun r ↦ S.g (γ₀ r) (J j r) (T r)) 0 (Icc 0 b) t₀) ∧
        (∀ i j : Fin 2, HasDerivWithinAt (fun r ↦ A r i j) (A' t₀ i j) (Icc 0 b) t₀) ∧
        (∀ i j : Fin 2,
          HasDerivWithinAt (fun r ↦ A' r i j)
            (-S.g (γ₀ t₀) (S.connection.extendCurvature (γ₀ t₀) (J j t₀) (T t₀) (T t₀)) (E_pt i t₀))
            (Icc 0 b) t₀) ∧
        (∃ R_loc : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ i j : Fin 2, ContinuousOn (fun r ↦ R_loc r i j) (Metric.ball t₀ r_t ∩ Icc 0 b)) ∧
          (∀ r ∈ Metric.ball t₀ r_t ∩ Icc 0 b,
            (∀ j : Fin 2, S.g (γ₀ r) (J j r) (T r) = 0) →
            ∀ i j : Fin 2, HasDerivWithinAt (fun r' ↦
              A' r' i j) (-(R_loc r * A r) i j) (Icc 0 b) r)) ∧
        (t₀ = 0 → A 0 = 1 ∧ A' 0 = B₀) ∧
        (∀ (v : Fin 2 → ℝ) (a : ℝ),
          let α_v : ℝ × ℝ → E := fun p ↦ φ (γ_all (p.1 • (v 0, v 1), Real.exp (a * p.1) * p.2))
          v 0 • e.continuousLinearMapAt ℝ q (J 0 t₀) + v 1 • e.continuousLinearMapAt ℝ q (J 1 t₀) +
            (a * t₀) • e.continuousLinearMapAt ℝ q (T t₀) = 0 →
          deriv (fun s ↦ α_v (s, t₀)) 0 = 0 ∧
          ∀ i : Fin 2,
            S.metricInCoord q (φ q)
              (deriv (fun t ↦ deriv (fun s ↦ α_v (s, t)) 0) t₀)
              (e.continuousLinearMapAt ℝ q (E_pt i t₀)) = (A' t₀ *ᵥ v) i) := by
    intro t₀ ht₀
    set q := γ₀ t₀
    let φ := extChartAt I q
    let e := trivializationAt E (TangentSpace I) q
    have hopen_loc : IsOpen ((Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut) ∩ γ_all ⁻¹' (chartAt H q).source) :=
      hγ_all_sm.continuousOn.isOpen_inter_preimage (Metric.isOpen_ball.prod hUt_open)
        (chartAt H q).open_source
    have hmem_loc : ((0 : ℝ × ℝ), t₀) ∈
        (Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut) ∩ γ_all ⁻¹' (chartAt H q).source :=
      ⟨⟨Metric.mem_ball_self hρ₁, hIcc_Ut ht₀⟩, by
        change γ_all (0, t₀) ∈ (chartAt H q).source; rw [hγ_all_0 t₀]; exact mem_chart_source H q⟩
    obtain ⟨r_t, hr_t, hr_sub⟩ := Metric.isOpen_iff.mp hopen_loc ((0 : ℝ × ℝ), t₀) hmem_loc
    have hγ₀_src : ∀ r ∈ Metric.ball t₀ r_t ∩ Icc 0 b, γ₀ r ∈ (chartAt H q).source := fun r hr ↦ by
      have hp : ((0 : ℝ × ℝ), r) ∈ Metric.ball ((0 : ℝ × ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr.1⟩
      simpa [hγ_all_0 r] using (hr_sub hp).2
    let α_all : (ℝ × ℝ) × ℝ → E := fun p ↦ φ (γ_all p)
    have hα_all_sm : ContDiffOn ℝ ∞ α_all (Metric.ball ((0 : ℝ × ℝ), t₀) r_t) := by
      have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, E) ∞ α_all (Metric.ball ((0 : ℝ × ℝ), t₀) r_t) :=
        (contMDiffOn_extChartAt (I := I) (x := q)).comp
          (hγ_all_sm.mono fun p hp ↦ (hr_sub hp).1)
          (fun p hp ↦ by simpa [φ, extChartAt_source] using (hr_sub hp).2)
      exact contMDiffOn_iff_contDiffOn.mp h1
    let α : Fin 2 → ℝ × ℝ → E := fun j p ↦ α_all (p.1 • ev j, p.2)
    have hnorm_ev (j : Fin 2) : ‖ev j‖ = 1 := by
      fin_cases j <;> simp [ev, Prod.norm_def]
    have hα_mem_ball (j : Fin 2) {p : ℝ × ℝ} (hp : p ∈ Metric.ball ((0 : ℝ), t₀) r_t) :
        (p.1 • ev j, p.2) ∈ Metric.ball ((0 : ℝ × ℝ), t₀) r_t := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
      refine ⟨?_, hp.2⟩
      change dist (p.1 • ev j) (0 : ℝ × ℝ) < r_t
      rw [dist_zero_right, norm_smul, hnorm_ev j, mul_one]
      simpa [dist_zero_right] using hp.1
    have hα_sm (j : Fin 2) : ContDiffOn ℝ ∞ (α j) (Metric.ball ((0 : ℝ), t₀) r_t) :=
      hα_all_sm.comp ((contDiffOn_fst.smul contDiffOn_const).prodMk contDiffOn_snd)
        (fun p hp ↦ hα_mem_ball j hp)
    let αs : Fin 2 → ℝ × ℝ → E := fun j p ↦ deriv (fun s ↦ α j (s, p.2)) p.1
    let αt : Fin 2 → ℝ × ℝ → E := fun j p ↦ deriv (fun t ↦ α j (p.1, t)) p.2
    let α₀ : ℝ → E := fun r ↦ φ (γ₀ r)
    let Jq : Fin 2 → ℝ → E := fun j r ↦ αs j (0, r)
    let Tq : ℝ → E := fun r ↦ e.continuousLinearMapAt ℝ (γ₀ r) (T r)
    let Wq : Fin 2 → ℝ → E := fun j r ↦ deriv (Jq j) r + S.christoffel q (α₀ r) (Tq r) (Jq j r)
    let Eq_pt : Fin 2 → ℝ → E := fun i r ↦ e.continuousLinearMapAt ℝ (γ₀ r) (E_pt i r)
    have hα_0_eq (j : Fin 2) (r : ℝ) : α j (0, r) = α₀ r := by
      dsimp [α, α_all, α₀]; rw [zero_smul, hγ_all_0 r]
    -- Geodesic ODE for `α j (s, t)` on `ball (0, t₀) r_t`.
    have hgeo_ball (j : Fin 2) : ∀ p ∈ Metric.ball ((0 : ℝ), t₀) r_t,
        αt j p = e.continuousLinearMapAt ℝ (γ_all (p.1 • ev j, p.2))
          (S.maxGeo (ν (p.1 • ev j)) p.2).snd ∧
        HasDerivAt (fun t' ↦ αt j (p.1, t'))
          (-S.christoffel q (α j p) (αt j p) (αt j p)) p.2 ∧
        S.metricInCoord q (α j p) (αt j p) (αt j p) = 0 := by
      intro p hp
      obtain ⟨ρ', hρ', hρ'_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
      have hmem_t : ∀ t' ∈ Metric.ball p.2 ρ', (p.1, t') ∈ Metric.ball ((0 : ℝ), t₀) r_t :=
        fun t' ht' ↦
        hρ'_sub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hρ',
          by simpa [Metric.mem_ball] using ht'⟩)
      have hsrc_t : ∀ t' ∈ Metric.ball p.2 ρ',
        (S.maxGeo (ν (p.1 • ev j)) t').proj ∈ (chartAt H q).source := fun t' ht' ↦
        (hr_sub (hα_mem_ball j (hmem_t t' ht'))).2
      have hdom_t : Metric.ball p.2 ρ' ⊆ S.geoDomain (ν (p.1 • ev j)) := fun t' ht' ↦ by
        have h1 := (hr_sub (hα_mem_ball j (hmem_t t' ht'))).1
        exact (hprod_sub ⟨hρ₁_sub h1.1, h1.2⟩).2
      obtain ⟨hα_geo, hv_geo⟩ :=
        (S.isGeodesicVelocityCurveOn_iff_coord Metric.isOpen_ball.uniqueDiffOn hsrc_t).mp
        ((S.isGeodesicVelocityCurveOn_maxGeo (ν (p.1 • ev j))).mono hdom_t)
      have hαt_hd := (hα_geo p.2 (Metric.mem_ball_self hρ')).hasDerivAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ'))
      have hαt_eq : αt j p = e.continuousLinearMapAt ℝ (γ_all (p.1 • ev j, p.2))
          (S.maxGeo (ν (p.1 • ev j)) p.2).snd := hαt_hd.deriv
      have hαt_ev : (fun t' ↦ αt j (p.1, t')) =ᶠ[𝓝 p.2]
          fun t' ↦ e.continuousLinearMapAt ℝ (S.maxGeo (ν (p.1 • ev j)) t').proj
            (S.maxGeo (ν (p.1 • ev j)) t').snd :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ')) fun t'
          ht' ↦
          ((hα_geo t' ht').hasDerivAt (Metric.isOpen_ball.mem_nhds ht')).deriv
      have hode : HasDerivAt (fun t' ↦
        αt j (p.1, t')) (-S.christoffel q (α j p) (αt j p) (αt j p)) p.2 := by
        have h1 := (hv_geo p.2 (Metric.mem_ball_self hρ')).hasDerivAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ'))
        have h2 := h1.congr_of_eventuallyEq hαt_ev
        change HasDerivAt (fun t' ↦ αt j (p.1, t'))
          (-S.christoffel q (α j p) (e.continuousLinearMapAt ℝ (γ_all (p.1 • ev j, p.2))
            (S.maxGeo (ν (p.1 • ev j)) p.2).snd) (e.continuousLinearMapAt ℝ (γ_all (p.1 • ev j,
              p.2))
            (S.maxGeo (ν (p.1 • ev j)) p.2).snd)) p.2 at h2
        rwa [← hαt_eq] at h2
      have hsrc_p : γ_all (p.1 • ev j, p.2) ∈ (chartAt H q).source := (hr_sub (hα_mem_ball j hp)).2
      have hbase_p : γ_all (p.1 • ev j, p.2) ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_p
      have hφ_inv_p : φ.symm (α j p) = γ_all (p.1 • ev j, p.2) :=
        φ.left_inv (by simpa [φ, extChartAt_source] using hsrc_p)
      have hsym_t : e.symmL ℝ (φ.symm (α j p)) (αt j p) = (S.maxGeo (ν (p.1 • ev j)) p.2).snd := by
        rw [hφ_inv_p, hαt_eq, Trivialization.symmL_apply e hbase_p,
          e.continuousLinearMapAt_apply_of_mem ℝ hbase_p, e.symm_apply_apply_mk hbase_p]
      have hnull_p : S.metricInCoord q (α j p) (αt j p) (αt j p) = 0 := by
        rw [S.metricInCoord_apply, hsym_t, hφ_inv_p]
        have hu_mem : p.1 • ev j ∈ Metric.ball (0 : ℝ × ℝ) ρ :=
          hρ₁_le (hr_sub (hα_mem_ball j hp)).1.1
        exact (g_maxGeo_const (S := S) (ν (p.1 • ev j)) (hdom_t (Metric.mem_ball_self hρ'))).trans
          (hν_null (p.1 • ev j) hu_mem).1.2
      exact ⟨hαt_eq, hode, hnull_p⟩
    have hJq_eq (j : Fin 2) {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) :
        Jq j r = e.continuousLinearMapAt ℝ (γ₀ r) (J j r) := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have hsrc : γ₀ r ∈ (chartAt H q).source := by
        have h : γ_all ((0 : ℝ) • ev j, r) ∈ (chartAt H q).source := (hr_sub (hα_mem_ball j hp)).2
        rwa [zero_smul, hγ_all_0 r] at h
      have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ (γ₀ r) (e.continuousLinearMapAt ℝ (γ₀ r)) := by
        refine (hasMFDerivAt_extChartAt (I := I) hsrc).congr_mfderiv ?_
        ext z
        rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
      have hγ_u_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun u ↦ γ_all (u, r)) (0 : ℝ × ℝ) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (fun u : ℝ × ℝ ↦
          (u, r)) (0 : ℝ × ℝ) :=
          contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
        have hmem_u : ((0 : ℝ × ℝ), r) ∈ Metric.ball (0 : ℝ × ℝ) ρ₁ ×ˢ Ut := by
          have h := (hr_sub (hα_mem_ball j hp)).1
          rwa [zero_smul] at h
        exact ((hγ_all_sm.contMDiffAt ((Metric.isOpen_ball.prod hUt_open).mem_nhds hmem_u)).comp
          (0 : ℝ × ℝ) h1).mdifferentiableAt (by simp)
      have hline_md : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ s • ev j) (0 : ℝ)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ev j)) := by
        rw [hasMFDerivAt_iff_hasFDerivAt]
        exact ((hasDerivAt_id (0 : ℝ)).smul_const (ev j)).congr_deriv
          (one_smul ℝ (ev j)) |>.hasFDerivAt
      have hcomp := (hγ_all_0 r ▸ hφ_md).comp (0 : ℝ × ℝ) hγ_u_md.hasMFDerivAt
      have hcomp2 := (by rw [zero_smul]; exact hcomp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E)
        (fun u ↦ φ (γ_all (u, r))) ((0 : ℝ) • ev j) _).comp (0 : ℝ) hline_md
      have hfd : HasFDerivAt (fun s ↦ α j (s, r))
          (((e.continuousLinearMapAt ℝ (γ_all (0, r))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun u ↦ γ_all (u, r)) 0)).comp
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ev j))) (0 : ℝ) :=
        hasMFDerivAt_iff_hasFDerivAt.mp hcomp2
      have h1 : Jq j r = e.continuousLinearMapAt ℝ (γ_all (0, r))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun u ↦ γ_all (u, r)) 0 (ev j)) := by
        dsimp only [Jq, αs]
        rw [hfd.hasDerivAt.deriv]
        change e.continuousLinearMapAt ℝ (γ_all (0, r))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun u ↦ γ_all (u, r)) 0 ((1 : ℝ) • ev j)) = _
        rw [one_smul]
      rw [h1]
      have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁),
          e.continuousLinearMapAt ℝ a₁ z = e.continuousLinearMapAt ℝ a₂ (h ▸ z) := by
        rintro _ _ rfl _; rfl
      exact haux (hγ_all_0 r) _
    have hTq_eq (j : Fin 2) {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) : αt j (0, r) = Tq r := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have h := (hgeo_ball j (0, r) hp).1
      dsimp only [γ_all, Tq, γ₀, T, u₀] at h ⊢
      rw [zero_smul, show (0 : ℝ × ℝ) = (0, 0) from rfl, hν0] at h
      exact h
    have hα₀_hd {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) : HasDerivAt α₀ (Tq r) r := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have h1 := ((hα_sm 0).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
      have hpt : HasDerivAt (fun t' : ℝ ↦ ((0 : ℝ), t')) ((0, 1) : ℝ × ℝ) r :=
        hasDerivAt_prodMk₂ (hasDerivAt_const r (0 : ℝ)) (hasDerivAt_id r)
      have h2 : HasDerivAt (fun t' ↦ α 0 (0, t')) (fderiv ℝ (α 0) (0, r) (0, 1)) r :=
        h1.hasFDerivAt.comp_hasDerivAt r hpt
      have hEq : (fun t' ↦ α 0 (0, t')) = α₀ := funext fun t' ↦ hα_0_eq 0 t'
      have hd_eq : fderiv ℝ (α 0) (0, r) (0, 1) = Tq r := by
        rw [← hTq_eq 0 hr]; exact h2.deriv.symm
      rw [hEq, hd_eq] at h2
      exact h2
    have hJq_sm (j : Fin 2) {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) : ContDiffAt ℝ ∞ (Jq j) r := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have hα_at := (hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds hp)
      have hDF : ContDiffAt ℝ ∞ (fderiv ℝ (α j)) (0, r) := hα_at.fderiv_right (m := ∞) (by simp)
      have h1 : ContDiffAt ℝ ∞ (fun t' ↦ fderiv ℝ (α j) (0, t') (1, 0)) r :=
        ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp _ hDF).comp r
          (contDiffAt_const.prodMk contDiffAt_id)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hr] with t' ht'
      have hpt' : ((0 : ℝ), t') ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using ht'⟩
      have hd :=
        ((hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds hpt')).differentiableAt (by simp)
      have h2 : HasDerivAt (fun s ↦ α j (s, t')) (fderiv ℝ (α j) (0, t') (1, 0)) (0 : ℝ) := by
        change HasDerivAt (α j ∘ fun s ↦ (s, t')) _ (0 : ℝ)
        exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_prodMk₂ (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t'))
      exact h2.deriv
    have hTq_sm {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) : ContDiffAt ℝ ∞ Tq r := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have hα_at := (hα_sm 0).contDiffAt (Metric.isOpen_ball.mem_nhds hp)
      have hDF : ContDiffAt ℝ ∞ (fderiv ℝ (α 0)) (0, r) := hα_at.fderiv_right (m := ∞) (by simp)
      have h1 : ContDiffAt ℝ ∞ (fun t' ↦ fderiv ℝ (α 0) (0, t') (0, 1)) r :=
        ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp _ hDF).comp r
          (contDiffAt_const.prodMk contDiffAt_id)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hr] with t' ht'
      have hpt' : ((0 : ℝ), t') ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using ht'⟩
      have hd :=
        ((hα_sm 0).contDiffAt (Metric.isOpen_ball.mem_nhds hpt')).differentiableAt (by simp)
      have h2 : HasDerivAt (fun s ↦ α 0 (0, s)) (fderiv ℝ (α 0) (0, t') (0, 1)) t' := by
        change HasDerivAt (α 0 ∘ fun s ↦ ((0 : ℝ), s)) _ t'
        exact hd.hasFDerivAt.comp_hasDerivAt t'
          (hasDerivAt_prodMk₂ (hasDerivAt_const t' (0 : ℝ)) (hasDerivAt_id t'))
      rw [← hTq_eq 0 ht']
      exact h2.deriv
    have hα₀_sm {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) : ContDiffAt ℝ ∞ α₀ r := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have h1 := ((hα_sm 0).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).comp r
        (contDiffAt_const.prodMk contDiffAt_id)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' ↦ (hα_0_eq 0 t').symm)
    have hWq_sm (j : Fin 2) {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) : ContDiffAt ℝ ∞ (Wq j) r := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have hsrc : γ₀ r ∈ (chartAt H q).source := by
        have h : γ_all ((0 : ℝ) • ev 0, r) ∈ (chartAt H q).source := (hr_sub (hα_mem_ball 0 hp)).2
        rwa [zero_smul, hγ_all_0 r] at h
      have hα_tgt : α₀ r ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hsrc)
      have hdJ : ContDiffAt ℝ ∞ (deriv (Jq j)) r :=
        (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp _
          ((hJq_sm j hr).fderiv_right (m := ∞) (by simp))
      have hΓ : ContDiffAt ℝ ∞ (fun t' ↦ S.christoffel q (α₀ t') (Tq t') (Jq j t')) r :=
        ((((S.contDiffOn_christoffel q).contDiffAt
          ((isOpen_extChartAt_target q).mem_nhds hα_tgt)).comp r
          (hα₀_sm hr)).clm_apply (hTq_sm hr)).clm_apply (hJq_sm j hr)
      exact hdJ.add hΓ
    have hs_uniq : UniqueDiffOn ℝ (Metric.ball t₀ r_t ∩ Icc 0 b) := fun r hr ↦ by
      rw [inter_comm];
      exact (uniqueDiffOn_Icc hb_pos r hr.2).inter (Metric.isOpen_ball.mem_nhds hr.1)
    have hEq_ode (i : Fin 2) : ∀ r ∈ Metric.ball t₀ r_t ∩ Icc 0 b,
        HasDerivWithinAt (Eq_pt i) (-S.christoffel q (α₀ r) (Tq r) (Eq_pt i r))
          (Metric.ball t₀ r_t ∩ Icc 0 b) r := by
      have hpar_loc : S.HasCovDerivAlong γ₀ (E_pt i) (fun _ ↦ 0) (Metric.ball t₀ r_t ∩ Icc 0 b) :=
        ⟨fun r hr ↦ ((hE_par i).mdiff r hr.2).mono inter_subset_right, fun r hr Z hZ ↦ by
          have h1 :=
            ((hE_par i).hasDerivWithinAt_g r hr.2 Z hZ).mono (s := Metric.ball t₀ r_t ∩ Icc 0 b)
            inter_subset_right
          have hmf : mfderivWithin 𝓘(ℝ, ℝ) I γ₀ (Metric.ball t₀ r_t ∩ Icc 0 b) r =
              mfderivWithin 𝓘(ℝ, ℝ) I γ₀ (Icc 0 b) r := by
            rw [inter_comm]; exact mfderivWithin_inter (Metric.isOpen_ball.mem_nhds hr.1)
          rwa [← hmf] at h1⟩
      obtain ⟨_, hode⟩ := (S.hasCovDerivAlong_iff_coord hs_uniq hγ₀_src).mp hpar_loc
      intro r hr
      have h1 := hode r hr
      have hα_dw : derivWithin α₀ (Metric.ball t₀ r_t ∩ Icc 0 b) r = Tq r :=
        ((hα₀_hd hr.1).hasDerivWithinAt).derivWithin (hs_uniq r hr)
      change HasDerivWithinAt (Eq_pt i)
        (e.continuousLinearMapAt ℝ (γ₀ r) 0 -
          S.christoffel q (α₀ r) (derivWithin α₀ (Metric.ball t₀ r_t ∩ Icc 0 b) r) (Eq_pt i r))
        (Metric.ball t₀ r_t ∩ Icc 0 b) r at h1
      rwa [map_zero, zero_sub, hα_dw] at h1
    have hJacobi_coord (j : Fin 2) {r : ℝ} (hr : r ∈ Metric.ball t₀ r_t) :
        deriv (Wq j) r + S.christoffel q (α₀ r) (Tq r) (Wq j r) =
          -S.curvInCoord q (α₀ r) (Jq j r) (Tq r) (Tq r) := by
      have hp : ((0 : ℝ), r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using hr⟩
      have hα_at := (hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds hp)
      have hDF : ContDiffAt ℝ ∞ (fderiv ℝ (α j)) (0, r) := hα_at.fderiv_right (m := ∞) (by simp)
      have hαt_at : ContDiffAt ℝ ∞ (αt j) (0, r) := by
        have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (α j) p (0, 1)) (0, r) :=
          (ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp _ hDF
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hp] with p hp'
        have hd :=
          ((hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds hp')).differentiableAt (by simp)
        have h2 : HasDerivAt (fun t' ↦ α j (p.1, t')) (fderiv ℝ (α j) p (0, 1)) p.2 := by
          change HasDerivAt (α j ∘ fun t' ↦ (p.1, t')) _ p.2
          exact hd.hasFDerivAt.comp_hasDerivAt p.2
            (hasDerivAt_prodMk₂ (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
        exact h2.deriv
      have hsrc : γ₀ r ∈ (chartAt H q).source := by
        have h : γ_all ((0 : ℝ) • ev 0, r) ∈ (chartAt H q).source := (hr_sub (hα_mem_ball 0 hp)).2
        rwa [zero_smul, hγ_all_0 r] at h
      have hα_tgt : α j (0, r) ∈ φ.target := by
        rw [hα_0_eq]; exact φ.map_source (by simpa [φ, extChartAt_source] using hsrc)
      have hcomm := S.coord_variation_comm (q := q) (α := α j) (V := αt j) (p := (0, r))
        (hα_at.of_le (by simp)) (hαt_at.of_le (by simp)) hα_tgt
      have hDtV_zero : ∀ p ∈ Metric.ball ((0 : ℝ), t₀) r_t,
          deriv (fun t' ↦ αt j (p.1, t')) p.2 + S.christoffel q (α j p) (αt j p) (αt j p) = 0 :=
            fun p hp' ↦ by
        rw [(hgeo_ball j p hp').2.1.deriv, neg_add_cancel]
      have hDtV_ev : (fun s ↦ deriv (fun t' ↦ αt j (s, t')) r +
          S.christoffel q (α j (s, r)) (αt j (s, r)) (αt j (s, r))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : E) :=
            by
        obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ((0 : ℝ), r) hp
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
        have hps : (s, r) ∈ Metric.ball ((0 : ℝ), t₀) r_t := hδsub (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Metric.mem_ball] using hs, by simpa using hδ⟩)
        exact hDtV_zero (s, r) hps
      have hDsV_ev : (fun t' ↦ deriv (fun s ↦ αt j (s, t')) 0 +
          S.christoffel q (α j (0, t')) (αs j (0, t')) (αt j (0, t'))) =ᶠ[𝓝 r] Wq j := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hr] with t' ht'
        have hpt' : ((0 : ℝ), t') ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff];
          exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using ht'⟩
        have hsym := S.coord_variation_symm (q := q) (α := α j) (p := (0, t'))
          (((hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds hpt')).of_le (by simp))
        dsimp only at hsym
        change deriv (fun s ↦
          αt j (s, t')) 0 + S.christoffel q (α j (0, t')) (αs j (0, t')) (αt j (0, t')) =
          deriv (Jq j) t' + S.christoffel q (α j (0, t')) (αt j (0, t')) (αs j (0, t')) at hsym
        rw [hα_0_eq j t', hTq_eq j ht'] at hsym ⊢
        exact hsym
      dsimp only at hcomm
      change (deriv (fun s ↦ deriv (fun t' ↦ αt j (s, t')) r +
          S.christoffel q (α j (s, r)) (αt j (s, r)) (αt j (s, r))) 0 +
        S.christoffel q (α j (0, r)) (αs j (0, r))
          (deriv (fun t' ↦
            αt j (0, t')) r + S.christoffel q (α j (0, r)) (αt j (0, r)) (αt j (0, r)))) -
        (deriv (fun t' ↦ deriv (fun s ↦ αt j (s, t')) 0 +
          S.christoffel q (α j (0, t')) (αs j (0, t')) (αt j (0, t'))) r +
        S.christoffel q (α j (0, r)) (αt j (0, r))
          (deriv (fun s ↦
            αt j (s, r)) 0 + S.christoffel q (α j (0, r)) (αs j (0, r)) (αt j (0, r)))) =
        S.curvInCoord q (α j (0, r)) (αs j (0, r)) (αt j (0, r)) (αt j (0, r)) at hcomm
      rw [hDtV_ev.deriv_eq, deriv_const, hDtV_zero (0, r) hp, map_zero, add_zero, zero_sub,
        hDsV_ev.deriv_eq, hDsV_ev.eq_of_nhds, hα_0_eq j r, hTq_eq j hr] at hcomm
      exact neg_eq_iff_eq_neg.mp hcomm
    have hJT_deriv (j : Fin 2) : HasDerivWithinAt (fun r ↦
      S.g (γ₀ r) (J j r) (T r)) 0 (Icc 0 b) t₀ := by
      have hp0 : ((0 : ℝ), t₀) ∈ Metric.ball ((0 : ℝ), t₀) r_t := Metric.mem_ball_self hr_t
      have hα_tgt : α₀ t₀ ∈ φ.target :=
        φ.map_source (by simpa [φ, extChartAt_source] using hγ₀_src t₀ ⟨Metric.mem_ball_self hr_t,
          ht₀⟩)
      have hT_ode : HasDerivAt Tq (-S.christoffel q (α₀ t₀) (Tq t₀) (Tq t₀)) t₀ := by
        have h1 := (hgeo_ball 0 (0, t₀) hp0).2.1
        rw [hα_0_eq 0 t₀, hTq_eq 0 (Metric.mem_ball_self hr_t)] at h1
        exact h1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t))
          fun r hr ↦ (hTq_eq 0 hr).symm)
      have h1 := S.hasDerivWithinAt_metricInCoord (q := q) (s := Metric.ball t₀ r_t ∩ Icc 0 b)
        hα_tgt rfl (hα₀_hd (Metric.mem_ball_self hr_t)).hasDerivWithinAt
        ((hJq_sm j (Metric.mem_ball_self hr_t)).differentiableAt
          (by simp)).hasDerivAt.hasDerivWithinAt
        hT_ode.hasDerivWithinAt
      have hEq_fun : EqOn (fun r ↦ S.g (γ₀ r) (J j r) (T r))
          (fun r ↦ S.metricInCoord q (α₀ r) (Jq j r) (Tq r)) (Metric.ball t₀ r_t ∩ Icc 0 b) := by
        intro r hr
        have hsrc := hγ₀_src r hr
        have hbase : γ₀ r ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
        have hinv (ξ : TangentSpace I (γ₀ r)) : e.symmL ℝ (γ₀ r)
          (e.continuousLinearMapAt ℝ (γ₀ r) ξ) = ξ := by
          rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase]
          exact e.symm_apply_apply_mk hbase ξ
        dsimp only
        rw [S.metricInCoord_apply, hJq_eq j hr.1]
        have hφ_inv : φ.symm (α₀ r) = γ₀ r :=
          φ.left_inv (by simpa [φ, extChartAt_source] using hsrc)
        dsimp only [Tq]; rw [hφ_inv, hinv, hinv]
      have hWT0 : S.metricInCoord q (α₀ t₀) (Wq j t₀) (Tq t₀) = 0 := by
        have hα_at := (hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds hp0)
        have hDF : ContDiffAt ℝ ∞ (fderiv ℝ (α j)) (0, t₀) := hα_at.fderiv_right (m := ∞) (by simp)
        have hαt_at : ContDiffAt ℝ ∞ (αt j) (0, t₀) := by
          have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (α j) p (0, 1)) (0, t₀) :=
            (ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp _ hDF
          refine h2.congr_of_eventuallyEq ?_
          filter_upwards [Metric.isOpen_ball.mem_nhds hp0] with p hp'
          have hd :=
            ((hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds hp')).differentiableAt (by simp)
          have h3 : HasDerivAt (fun t' ↦ α j (p.1, t')) (fderiv ℝ (α j) p (0, 1)) p.2 := by
            change HasDerivAt (α j ∘ fun t' ↦ (p.1, t')) _ p.2
            exact hd.hasFDerivAt.comp_hasDerivAt p.2
              (hasDerivAt_prodMk₂ (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
          exact h3.deriv
        have hαs_hd : HasDerivAt (fun s ↦ α j (s, t₀)) (Jq j t₀) (0 : ℝ) := by
          have hd := hα_at.differentiableAt (by simp)
          have h2 : HasDerivAt (fun s ↦ α j (s, t₀)) (fderiv ℝ (α j) (0, t₀) (1, 0)) (0 : ℝ) := by
            change HasDerivAt (α j ∘ fun s ↦ (s, t₀)) _ (0 : ℝ)
            exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              (hasDerivAt_prodMk₂ (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t₀))
          have heq : fderiv ℝ (α j) (0, t₀) (1, 0) = Jq j t₀ := h2.deriv.symm
          rwa [heq] at h2
        have hαt_ds : HasDerivAt (fun s ↦ αt j (s, t₀)) (deriv (fun s ↦ αt j (s, t₀)) 0) (0 : ℝ) :=
          by
          have h2 : HasDerivAt (fun s ↦ αt j (s, t₀)) (fderiv ℝ (αt j) (0, t₀) (1, 0)) (0 : ℝ) := by
            change HasDerivAt (αt j ∘ fun s ↦ (s, t₀)) _ (0 : ℝ)
            exact (hαt_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              (hasDerivAt_prodMk₂ (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t₀))
          exact h2.differentiableAt.hasDerivAt
        have hds := S.hasDerivWithinAt_metricInCoord (q := q) (s := univ) hα_tgt (hα_0_eq j t₀)
          hαs_hd.hasDerivWithinAt hαt_ds.hasDerivWithinAt hαt_ds.hasDerivWithinAt
        rw [hasDerivWithinAt_univ] at hds
        have h0_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
            fun s ↦ S.metricInCoord q (α j (s, t₀)) (αt j (s, t₀)) (αt j (s, t₀)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)] with s hs
          have hps : (s, t₀) ∈ Metric.ball ((0 : ℝ), t₀) r_t := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Metric.mem_ball] using hs, by simpa using hr_t⟩
          exact (hgeo_ball j (s, t₀) hps).2.2.symm
        have huniq := (hds.congr_of_eventuallyEq h0_ev).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        have hsym :=
          S.coord_variation_symm (q := q) (α := α j) (p := (0, t₀)) (hα_at.of_le (by simp))
        dsimp only at hsym
        change deriv (fun s ↦
          αt j (s, t₀)) 0 + S.christoffel q (α j (0, t₀)) (Jq j t₀) (αt j (0, t₀)) =
          deriv (Jq j) t₀ + S.christoffel q (α j (0, t₀)) (αt j (0, t₀)) (Jq j t₀) at hsym
        rw [hα_0_eq j t₀, hTq_eq j (Metric.mem_ball_self hr_t)] at hsym
        rw [hTq_eq j (Metric.mem_ball_self hr_t)] at huniq
        rw [S.metricInCoord_symm q (α₀ t₀) (Tq t₀)] at huniq
        have hWT0_aux : S.metricInCoord q (α₀ t₀)
            (deriv (fun s ↦
              αt j (s, t₀)) 0 + S.christoffel q (α₀ t₀) (Jq j t₀) (Tq t₀)) (Tq t₀) = 0 := by
          linarith
        change S.metricInCoord q (α₀ t₀) (deriv (Jq j) t₀ +
          S.christoffel q (α₀ t₀) (Tq t₀) (Jq j t₀)) (Tq t₀) = 0
        rw [← hsym]
        exact hWT0_aux
      have h2 : HasDerivWithinAt (fun r ↦ S.g (γ₀ r) (J j r) (T r)) 0
          (Metric.ball t₀ r_t ∩ Icc 0 b) t₀ :=
        (h1.congr hEq_fun (hEq_fun ⟨Metric.mem_ball_self hr_t, ht₀⟩)).congr_deriv (by
          rw [neg_add_cancel, map_zero, add_zero]; exact hWT0)
      rw [inter_comm] at h2
      exact (hasDerivWithinAt_inter (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t))).mp h2
    -- Fact (2) & (3): First derivative of `A r i j` on `ball t₀ r_t ∩ Icc 0 b`.
    have hA_deriv_loc : ∀ r ∈ Metric.ball t₀ r_t ∩ Icc 0 b, ∀ i j : Fin 2,
        HasDerivWithinAt (fun r' ↦ A r' i j) (S.metricInCoord q (α₀ r) (Wq j r) (Eq_pt i r))
          (Icc 0 b) r := by
      intro r hr i j
      have hα_tgt : α₀ r ∈ φ.target :=
        φ.map_source (by simpa [φ, extChartAt_source] using hγ₀_src r hr)
      have h1 := S.hasDerivWithinAt_metricInCoord (q := q) (s := Metric.ball t₀ r_t ∩ Icc 0 b)
        hα_tgt rfl (hα₀_hd hr.1).hasDerivWithinAt
        ((hJq_sm j hr.1).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
        (hEq_ode i r hr)
      have hEq_fun : EqOn (fun r' ↦ A r' i j)
          (fun r' ↦
            S.metricInCoord q (α₀ r') (Jq j r') (Eq_pt i r')) (Metric.ball t₀ r_t ∩ Icc 0 b) := by
        intro r' hr'
        have hsrc := hγ₀_src r' hr'
        have hbase : γ₀ r' ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
        have hinv (ξ : TangentSpace I (γ₀ r')) : e.symmL ℝ (γ₀ r')
          (e.continuousLinearMapAt ℝ (γ₀ r') ξ) = ξ := by
          rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase]
          exact e.symm_apply_apply_mk hbase ξ
        dsimp only [A, Matrix.of_apply, Eq_pt]
        rw [S.metricInCoord_apply, hJq_eq j hr'.1,
          φ.left_inv (by simpa [φ, extChartAt_source] using hsrc), hinv, hinv]
      have h2 :=
        (h1.congr hEq_fun (hEq_fun hr)).congr_deriv (by rw [neg_add_cancel, map_zero, add_zero])
      rw [inter_comm] at h2
      exact (hasDerivWithinAt_inter (Metric.isOpen_ball.mem_nhds hr.1)).mp h2
    have hA'_eq_loc : ∀ r ∈ Metric.ball t₀ r_t ∩ Icc 0 b, ∀ i j : Fin 2,
        A' r i j = S.metricInCoord q (α₀ r) (Wq j r) (Eq_pt i r) := fun r hr i j ↦
      (hA_deriv_loc r hr i j).derivWithin (uniqueDiffOn_Icc hb_pos r hr.2)
    -- Fact (4) & (6): Second derivative of `A` on `ball t₀ r_t ∩ Icc 0 b`.
    have hA''_loc : ∀ r ∈ Metric.ball t₀ r_t ∩ Icc 0 b, ∀ i j : Fin 2,
        HasDerivWithinAt (fun r' ↦ A' r' i j)
          (-S.metricInCoord q (α₀ r) (S.curvInCoord q (α₀ r) (Jq j r) (Tq r) (Tq r)) (Eq_pt i r))
          (Icc 0 b) r := by
      intro r hr i j
      have hα_tgt : α₀ r ∈ φ.target :=
        φ.map_source (by simpa [φ, extChartAt_source] using hγ₀_src r hr)
      have h1 := S.hasDerivWithinAt_metricInCoord (q := q) (s := Metric.ball t₀ r_t ∩ Icc 0 b)
        hα_tgt rfl (hα₀_hd hr.1).hasDerivWithinAt
        ((hWq_sm j hr.1).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
        (hEq_ode i r hr)
      have hEq_fun : EqOn (fun r' ↦ A' r' i j)
          (fun r' ↦
            S.metricInCoord q (α₀ r') (Wq j r') (Eq_pt i r')) (Metric.ball t₀ r_t ∩ Icc 0 b) :=
        fun r' hr' ↦ hA'_eq_loc r' hr' i j
      have h2 := (h1.congr hEq_fun (hEq_fun hr)).congr_deriv (by
        rw [neg_add_cancel, map_zero, add_zero, hJacobi_coord j hr.1, map_neg, neg_apply])
      rw [inter_comm] at h2
      exact (hasDerivWithinAt_inter (Metric.isOpen_ball.mem_nhds hr.1)).mp h2
    -- Local continuous tidal matrix `R_loc` on `ball t₀ r_t ∩ Icc 0 b`.
    let R_loc : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ Matrix.of fun i j ↦
      S.metricInCoord q (α₀ r) (S.curvInCoord q (α₀ r) (Eq_pt j r) (Tq r) (Tq r)) (Eq_pt i r)
    have hR_loc_cont : ∀ i j : Fin 2, ContinuousOn (fun r ↦
      R_loc r i j) (Metric.ball t₀ r_t ∩ Icc 0 b) :=
      fun i j ↦ continuousOn_metricInCoord_curvInCoord (S := S) (q := q)
        (fun r hr ↦ (hα₀_sm hr.1).continuousAt.continuousWithinAt)
        (fun r hr ↦ φ.map_source (by simpa [φ, extChartAt_source] using hγ₀_src r hr))
        (fun r hr ↦ (hEq_ode j r hr).continuousWithinAt)
        (fun r hr ↦ (hTq_sm hr.1).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hTq_sm hr.1).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hEq_ode i r hr).continuousWithinAt)
    -- Assemble all 7 local facts.
    refine ⟨r_t, hr_t, hγ₀_src, hJT_deriv,
      fun i j ↦ hA_deriv_loc t₀ ⟨Metric.mem_ball_self hr_t, ht₀⟩ i j |>.congr_deriv
        (hA'_eq_loc t₀ ⟨Metric.mem_ball_self hr_t, ht₀⟩ i j).symm,
      fun i j ↦ ?_,
      ⟨R_loc, hR_loc_cont, fun r hr hJT0 i j ↦ ?_⟩,
      fun ht0_0 ↦ ?_,
      fun v a hsum0 ↦ ?_⟩
    · have h := hA''_loc t₀ ⟨Metric.mem_ball_self hr_t, ht₀⟩ i j
      refine h.congr_deriv ?_
      have hq_base : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
      have hinv (ξ : TangentSpace I q) : e.symmL ℝ q (e.continuousLinearMapAt ℝ q ξ) = ξ := by
        rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
        exact e.symm_apply_apply_mk hq_base ξ
      rw [hJq_eq j (Metric.mem_ball_self hr_t)]
      dsimp only [α₀, Tq, Eq_pt]
      have hcurv := S.triv_extendCurvature_eq_curvInCoord q (J j t₀) (T t₀) (T t₀)
      rw [← hcurv, S.metricInCoord_apply, extChartAt_to_inv q, hinv, hinv]
    · have h := hA''_loc r hr i j
      refine h.congr_deriv ?_
      have hsrc := hγ₀_src r hr
      have hbase : γ₀ r ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
      have hα_tgt : α₀ r ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hsrc)
      have hfr := hframe r hr.2
      have hexp_J := eq_nullFrame_expansion (S := S) hdimM hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1
        hfr.2.2.2.2.1 hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.1
        hfr.2.2.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.2.2 (hJT0 j)
      have hJq_exp : Jq j r = A r 0 j • Eq_pt 0 r + A r 1 j • Eq_pt 1 r +
          (-S.g (γ₀ r) (J j r) (L_pt r)) • Tq r := by
        conv_lhs => rw [hJq_eq j hr.1, hexp_J]
        rw [map_add, map_add, map_smul, map_smul, map_smul]
        rfl
      have hcurv_TT : S.curvInCoord q (α₀ r) (Tq r) (Tq r) (Tq r) = 0 := by
        dsimp only [curvInCoord]; rw [sub_self, zero_add, sub_self]
      rw [hJq_exp, S.curvInCoord_add₁ hα_tgt, S.curvInCoord_add₁ hα_tgt,
        S.curvInCoord_smul₁ hα_tgt, S.curvInCoord_smul₁ hα_tgt, S.curvInCoord_smul₁ hα_tgt,
        hcurv_TT, smul_zero, add_zero, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        map_smul, smul_apply, smul_eq_mul]
      simp only [R_loc, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
      ring
    · subst ht0_0
      have hq_eq : q = q₀ := hγ0_0
      constructor
      · ext i j
        dsimp only [A, Matrix.of_apply]
        rw [hJ0_val j]
        fin_cases i <;> fin_cases j <;> dsimp only
        · change S.g (γ₀ 0) (hγ0_0.symm ▸ mfderiv I' I ι y₀ e₁) (E₀ 0) = 1
          rw [hE₀_0, hg_tr hγ0_0]; exact hpair.1
        · change S.g (γ₀ 0) (hγ0_0.symm ▸ mfderiv I' I ι y₀ e₂) (E₀ 0) = 0
          rw [hE₀_0, hg_tr hγ0_0, S.symm]; exact hpair.2.2
        · change S.g (γ₀ 0) (hγ0_0.symm ▸ mfderiv I' I ι y₀ e₁) (E₁ 0) = 0
          rw [hE₁_0, hg_tr hγ0_0]; exact hpair.2.2
        · change S.g (γ₀ 0) (hγ0_0.symm ▸ mfderiv I' I ι y₀ e₂) (E₁ 0) = 1
          rw [hE₁_0, hg_tr hγ0_0]; exact hpair.2.1
      · ext i j
        rw [hA'_eq_loc 0 ⟨Metric.mem_ball_self hr_t, ⟨le_rfl, hb_pos.le⟩⟩ i j, hB0_eq i j]
        have hsym := S.coord_variation_symm (q := q) (α := α j) (p := (0, 0))
          (((hα_sm j).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t))).of_le
            (by simp))
        dsimp only at hsym
        change deriv (fun s ↦ αt j (s, 0)) 0 + S.christoffel q (α j (0, 0)) (Jq j 0) (αt j (0, 0)) =
          deriv (Jq j) 0 + S.christoffel q (α j (0, 0)) (αt j (0, 0)) (Jq j 0) at hsym
        rw [hα_0_eq j 0, hTq_eq j (Metric.mem_ball_self hr_t)] at hsym
        have hWq0 : Wq j 0 = deriv (fun s ↦
          αt j (s, 0)) 0 + S.christoffel q (α₀ 0) (Jq j 0) (Tq 0) :=
          hsym.symm
        rw [hWq0]
        have hαt_eq_νc : (fun s ↦ αt j (s, 0)) =ᶠ[𝓝 (0 : ℝ)]
            fun s ↦ e.continuousLinearMapAt ℝ (ν (s • ev j)).proj (ν (s • ev j)).snd := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)] with s hs
          have hps : (s, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_t := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Metric.mem_ball] using hs, by simpa using hr_t⟩
          have h1 := (hgeo_ball j (s, 0) hps).1
          dsimp only [γ_all] at h1
          rw [S.maxGeo_zero] at h1
          exact h1
        have hαs_eq_Gc : (fun s ↦ α j (s, 0)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ φ (ι (F (s • ev j))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)] with s hs
          have hps : (s, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_t := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Metric.mem_ball] using hs, by simpa using hr_t⟩
          have hu : s • ev j ∈ Metric.ball (0 : ℝ × ℝ) ρ := hρ₁_le (hr_sub (hα_mem_ball j hps)).1.1
          dsimp only [α, α_all, γ_all]; rw [S.maxGeo_zero, hν_proj _ hu]
        have hcast : ∀ {a₁ a₂ : M} (h : a₁ = a₂)
            (G₁ : ℝ × ℝ → E) (ν₁ : ℝ × ℝ → E),
            (∀ u, G₁ u = extChartAt I a₁ (ι (F u))) →
            (∀ u,
              ν₁ u =
              (trivializationAt E (TangentSpace I) a₁).continuousLinearMapAt ℝ (ν u).proj
              (ν u).snd) →
            ∀ (a_v b_v c_v d_v : E),
            a_v = fderiv ℝ ν₁ (0, 0) (ev j) →
            b_v = fderiv ℝ G₁ (0, 0) (ev j) →
            c_v = ν₁ (0, 0) →
            d_v = fderiv ℝ G₁ (0, 0) (ev i) →
            S.metricInCoord a₁ (extChartAt I a₁ a₁) (a_v +
              S.christoffel a₁ (extChartAt I a₁ a₁) b_v c_v) d_v =
            S.metricInCoord a₂ (extChartAt I a₂ a₂)
              (fderiv ℝ (fun u ↦
                (trivializationAt E (TangentSpace I) a₂).continuousLinearMapAt ℝ (ν u).proj
                (ν u).snd) (0, 0) (ev j) +
                S.christoffel a₂ (extChartAt I a₂ a₂)
                  (fderiv ℝ (fun u ↦ extChartAt I a₂ (ι (F u))) (0, 0) (ev j))
                  ((trivializationAt E (TangentSpace I) a₂).continuousLinearMapAt ℝ (ν (0,
                    0)).proj (ν (0, 0)).snd))
              (fderiv ℝ (fun u ↦ extChartAt I a₂ (ι (F u))) (0, 0) (ev i)) := by
          rintro a₁ _ rfl G₁ ν₁ hG₁ hν₁ a_v b_v c_v d_v ha hb hc hd
          have hGeq : G₁ = fun u ↦ extChartAt I a₁ (ι (F u)) := funext hG₁
          have hνeq : ν₁ = fun u ↦
            (trivializationAt E (TangentSpace I) a₁).continuousLinearMapAt ℝ (ν u).proj (ν u).snd :=
            funext hν₁
          rw [ha, hb, hc, hd, hGeq, hνeq]
        let G₁ : ℝ × ℝ → E := fun u ↦ φ (ι (F u))
        let ν₁ : ℝ × ℝ → E := fun u ↦ e.continuousLinearMapAt ℝ (ν u).proj (ν u).snd
        have hline_j : HasDerivAt (fun s : ℝ ↦ s • ev j) (ev j) (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ev j)
        have hline_i : HasDerivAt (fun s : ℝ ↦ s • ev i) (ev i) (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ev i)
        have h0s (k : Fin 2) : (0 : ℝ) • ev k = (0, 0) := zero_smul ℝ (ev k)
        have hν₁_diff : DifferentiableAt ℝ ν₁ (0, 0) := by
          have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun u ↦ (e (ν u)).2) (0 : ℝ × ℝ) := by
            have h2 := (contMDiffAt_totalSpace_iff.mp (hν_sm.contMDiffAt
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)))).2
            have hproj0 : (ν (0 : ℝ × ℝ)).proj = q := by
              rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, hν0, hq_eq]
            simpa only [hproj0] using h2
          have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ ν₁ (0 : ℝ × ℝ) := by
            refine h1.congr_of_eventuallyEq ?_
            filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)] with u hu
            have hbase_u : (ν u).proj ∈ e.baseSet := by
              rw [hν_proj u hu]
              change ι (F u) ∈ (trivializationAt E (TangentSpace I) q).baseSet
              rw [hq_eq, TangentBundle.trivializationAt_baseSet]
              exact hιF_src u hu
            exact e.continuousLinearMapAt_apply_of_mem ℝ hbase_u _
          exact (contMDiffAt_iff_contDiffAt.mp h2).differentiableAt (by simp)
        have hG₁_diff : DifferentiableAt ℝ G₁ (0, 0) := by
          have hF0' : F (0, 0) = y₀ := by
            dsimp only [F]; rw [zero_smul, zero_smul, add_zero, add_zero, extChartAt_to_inv (I :=
              I') y₀]
          have hsrc0 : ι (F (0, 0)) ∈ (chartAt H q).source := by
            rw [hF0', show ι y₀ = q₀ from rfl, ← hq_eq]; exact mem_chart_source H q
          have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ G₁ (0, 0) :=
            (contMDiffAt_extChartAt' hsrc0).comp (0, 0)
              ((hι.1 (F (0, 0))).comp (0,
                0) (hF_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))))
          exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
        have ha_v : deriv (fun s ↦ αt j (s, 0)) 0 = fderiv ℝ ν₁ (0, 0) (ev j) := by
          rw [hαt_eq_νc.deriv_eq]
          have hfd : HasFDerivAt ν₁ (fderiv ℝ ν₁ (0, 0)) ((0 : ℝ) • ev j) := by
            rw [h0s j]; exact hν₁_diff.hasFDerivAt
          have hd : HasDerivAt (fun s ↦ ν₁ (s • ev j)) (fderiv ℝ ν₁ (0, 0) (ev j)) (0 : ℝ) := by
            change HasDerivAt (ν₁ ∘ fun s : ℝ ↦ s • ev j) _ (0 : ℝ)
            exact hfd.comp_hasDerivAt (0 : ℝ) hline_j
          exact hd.deriv
        have hb_v : Jq j 0 = fderiv ℝ G₁ (0, 0) (ev j) := by
          dsimp only [Jq, αs]; rw [hαs_eq_Gc.deriv_eq]
          have hfd : HasFDerivAt G₁ (fderiv ℝ G₁ (0, 0)) ((0 : ℝ) • ev j) := by
            rw [h0s j]; exact hG₁_diff.hasFDerivAt
          have hd : HasDerivAt (fun s ↦ G₁ (s • ev j)) (fderiv ℝ G₁ (0, 0) (ev j)) (0 : ℝ) := by
            change HasDerivAt (G₁ ∘ fun s : ℝ ↦ s • ev j) _ (0 : ℝ)
            exact hfd.comp_hasDerivAt (0 : ℝ) hline_j
          exact hd.deriv
        have hc_v : Tq 0 = ν₁ (0, 0) := by
          change e.continuousLinearMapAt ℝ (S.maxGeo p₀ 0).proj (S.maxGeo p₀ 0).snd =
            e.continuousLinearMapAt ℝ (ν (0, 0)).proj (ν (0, 0)).snd
          rw [S.maxGeo_zero, hν0]
        have hd_v : Eq_pt i 0 = fderiv ℝ G₁ (0, 0) (ev i) := by
          have hαs_i : (fun s ↦ α i (s, 0)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ φ (ι (F (s • ev i))) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)] with s hs
            have hps : (s, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_t := by
              rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by simpa [Metric.mem_ball] using hs, by simpa using hr_t⟩
            have hu : s • ev i ∈ Metric.ball (0 : ℝ × ℝ) ρ :=
              hρ₁_le (hr_sub (hα_mem_ball i hps)).1.1
            dsimp only [α, α_all, γ_all]; rw [S.maxGeo_zero, hν_proj _ hu]
          have hJi : Jq i 0 = fderiv ℝ G₁ (0, 0) (ev i) := by
            dsimp only [Jq, αs]; rw [hαs_i.deriv_eq]
            have hfd : HasFDerivAt G₁ (fderiv ℝ G₁ (0, 0)) ((0 : ℝ) • ev i) := by
              rw [h0s i]; exact hG₁_diff.hasFDerivAt
            have hd : HasDerivAt (fun s ↦ G₁ (s • ev i)) (fderiv ℝ G₁ (0, 0) (ev i)) (0 : ℝ) := by
              change HasDerivAt (G₁ ∘ fun s : ℝ ↦ s • ev i) _ (0 : ℝ)
              exact hfd.comp_hasDerivAt (0 : ℝ) hline_i
            exact hd.deriv
          rw [← hJi, hJq_eq i (Metric.mem_ball_self hr_t), hJ0_val i]
          dsimp only [Eq_pt]
          congr 1
          fin_cases i
          · exact hE₀_0
          · exact hE₁_0
        exact hcast hq_eq G₁ ν₁ (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ _ _ ha_v hb_v hc_v hd_v
    · -- Fact (7): Rescaled variation `α_v (s, t) := α_all (s • (v 0, v 1), exp (a * s) * t)`
      -- at `t₀`.
      dsimp only
      let α_v : ℝ × ℝ → E := fun p ↦ α_all (p.1 • (v 0, v 1), Real.exp (a * p.1) * p.2)
      -- For every `t` near `t₀`, `deriv (fun s ↦ α_v (s, t)) 0 = v 0 • Jq 0 t + v 1 • Jq 1 t + (a *
      -- t) • Tq t`.
      have hα_v_ds : (fun t ↦ deriv (fun s ↦ α_v (s, t)) 0) =ᶠ[𝓝 t₀]
          fun t ↦ v 0 • Jq 0 t + v 1 • Jq 1 t + (a * t) • Tq t := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)] with t ht
        have hp_all : ((0 : ℝ × ℝ), t) ∈ Metric.ball ((0 : ℝ × ℝ), t₀) r_t := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hr_t, by simpa [Metric.mem_ball] using ht⟩
        have hd_all : DifferentiableAt ℝ α_all ((0 : ℝ × ℝ), t) :=
          (hα_all_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hp_all)).differentiableAt (by simp)
        have harg : HasDerivAt (fun s : ℝ ↦ (s • (v 0, v 1), Real.exp (a * s) * t))
            ((v 0, v 1), a * t) (0 : ℝ) := by
          have h1 : HasDerivAt (fun s : ℝ ↦ s • (v 0, v 1)) (v 0, v 1) (0 : ℝ) := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((v 0, v 1) : ℝ × ℝ)
          have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * t) (a * t) (0 : ℝ) := by
            have he : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) a (0 : ℝ) := by
              have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a (0 : ℝ) := by
                simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
              simpa using hlin.exp
            exact he.mul_const t
          exact hasDerivAt_prodMk₂ h1 h2
        have h0_arg : ((0 : ℝ) • (v 0, v 1), Real.exp (a * (0 : ℝ)) * t) = ((0 : ℝ × ℝ), t) := by
          simp
        have hfd_all : HasFDerivAt α_all (fderiv ℝ α_all ((0 : ℝ × ℝ), t))
            ((0 : ℝ) • (v 0, v 1), Real.exp (a * (0 : ℝ)) * t) := by
          rw [h0_arg]; exact hd_all.hasFDerivAt
        have hcomp : HasDerivAt (fun s : ℝ ↦ α_v (s, t))
            (fderiv ℝ α_all ((0 : ℝ × ℝ), t) ((v 0, v 1), a * t)) (0 : ℝ) := by
          change HasDerivAt (α_all ∘ fun s : ℝ ↦ (s • (v 0, v 1), Real.exp (a * s) * t)) _ (0 : ℝ)
          exact hfd_all.comp_hasDerivAt (0 : ℝ) harg
        have hJj_eq (j : Fin 2) : fderiv ℝ α_all ((0 : ℝ × ℝ), t) (ev j, (0 : ℝ)) = Jq j t := by
          have hline : HasDerivAt (fun s : ℝ ↦ (s • ev j, t)) (ev j, (0 : ℝ)) (0 : ℝ) :=
            hasDerivAt_prodMk₂ (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ev j))
              (hasDerivAt_const (0 : ℝ) t)
          have h0_j : ((0 : ℝ) • ev j, t) = ((0 : ℝ × ℝ), t) := by simp
          have hfd_j : HasFDerivAt α_all (fderiv ℝ α_all ((0 : ℝ × ℝ), t)) ((0 : ℝ) • ev j, t) := by
            rw [h0_j]; exact hd_all.hasFDerivAt
          have h1 : HasDerivAt (fun s : ℝ ↦
            α j (s, t)) (fderiv ℝ α_all ((0 : ℝ × ℝ), t) (ev j, (0 : ℝ))) (0 : ℝ) := by
            change HasDerivAt (α_all ∘ fun s : ℝ ↦ (s • ev j, t)) _ (0 : ℝ)
            exact hfd_j.comp_hasDerivAt (0 : ℝ) hline
          exact h1.deriv.symm
        have hT_eq : fderiv ℝ α_all ((0 : ℝ × ℝ), t) ((0 : ℝ × ℝ), (1 : ℝ)) = Tq t := by
          have hline : HasDerivAt (fun t' : ℝ ↦ ((0 : ℝ × ℝ), t')) ((0 : ℝ × ℝ), (1 : ℝ)) t :=
            hasDerivAt_prodMk₂ (hasDerivAt_const t (0 : ℝ × ℝ)) (hasDerivAt_id t)
          have h1 : HasDerivAt (fun t' : ℝ ↦ α_all ((0 : ℝ × ℝ), t'))
              (fderiv ℝ α_all ((0 : ℝ × ℝ), t) ((0 : ℝ × ℝ), (1 : ℝ))) t := by
            change HasDerivAt (α_all ∘ fun t' : ℝ ↦ ((0 : ℝ × ℝ), t')) _ t
            exact hd_all.hasFDerivAt.comp_hasDerivAt t hline
          have hEq : (fun t' ↦ α_all ((0 : ℝ × ℝ), t')) = α₀ := funext fun t' ↦ by
            dsimp [α_all, α₀]; rw [hγ_all_0 t']
          rw [hEq] at h1
          exact (h1.unique (hα₀_hd ht))
        have hdecomp : (((v 0, v 1) : ℝ × ℝ), a * t) =
            v 0 • (ev 0, (0 : ℝ)) + v 1 • (ev 1, (0 : ℝ)) + (a * t) • ((0 : ℝ × ℝ), (1 : ℝ)) := by
          ext <;> simp [ev]
        rw [hcomp.deriv, hdecomp, map_add, map_add, map_smul, map_smul, map_smul,
          hJj_eq 0, hJj_eq 1, hT_eq]
      have hsum0' : v 0 • Jq 0 t₀ + v 1 • Jq 1 t₀ + (a * t₀) • Tq t₀ = 0 := by
        rw [hJq_eq 0 (Metric.mem_ball_self hr_t), hJq_eq 1 (Metric.mem_ball_self hr_t)]
        exact hsum0
      refine ⟨hα_v_ds.eq_of_nhds.trans hsum0', fun i ↦ ?_⟩
      have hT_ode : HasDerivAt Tq (-S.christoffel q (α₀ t₀) (Tq t₀) (Tq t₀)) t₀ := by
        have h1 := (hgeo_ball 0 (0, t₀) (Metric.mem_ball_self hr_t)).2.1
        rw [hα_0_eq 0 t₀, hTq_eq 0 (Metric.mem_ball_self hr_t)] at h1
        exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)) fun r hr ↦ (hTq_eq 0 hr).symm)
      have hd_rhs : HasDerivAt (fun t ↦ v 0 • Jq 0 t + v 1 • Jq 1 t + (a * t) • Tq t)
          (v 0 • deriv (Jq 0) t₀ + v 1 • deriv (Jq 1) t₀ +
            (a • Tq t₀ + (a * t₀) • (-S.christoffel q (α₀ t₀) (Tq t₀) (Tq t₀)))) t₀ := by
        have hJ0_d :=
          ((hJq_sm 0 (Metric.mem_ball_self hr_t)).differentiableAt (by simp)).hasDerivAt.const_smul
          (v 0)
        have hJ1_d :=
          ((hJq_sm 1 (Metric.mem_ball_self hr_t)).differentiableAt (by simp)).hasDerivAt.const_smul
          (v 1)
        have hat_d : HasDerivAt (fun t : ℝ ↦ a * t) a t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul a
        exact ((hJ0_d.add hJ1_d).add (hat_d.smul hT_ode)).congr_deriv (by abel)
      have hderiv_eq : deriv (fun t ↦ deriv (fun s ↦ α_v (s, t)) 0) t₀ =
          v 0 • Wq 0 t₀ + v 1 • Wq 1 t₀ + a • Tq t₀ := by
        rw [hα_v_ds.deriv_eq, hd_rhs.deriv]
        have hlin_J : v 0 • Jq 0 t₀ + v 1 • Jq 1 t₀ = -(a * t₀) • Tq t₀ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum0'
        have hΓ_eq : v 0 • S.christoffel q (α₀ t₀) (Tq t₀) (Jq 0 t₀) +
            v 1 • S.christoffel q (α₀ t₀) (Tq t₀) (Jq 1 t₀) =
            (a * t₀) • (-S.christoffel q (α₀ t₀) (Tq t₀) (Tq t₀)) := by
          rw [← map_smul, ← map_smul, ← map_add, hlin_J, neg_smul, map_neg, map_smul, smul_neg]
        dsimp only [Wq]
        rw [smul_add, smul_add]
        calc v 0 • deriv (Jq 0) t₀ + v 1 • deriv (Jq 1) t₀ +
              (a • Tq t₀ + (a * t₀) • -S.christoffel q (α₀ t₀) (Tq t₀) (Tq t₀))
            = v 0 • deriv (Jq 0) t₀ + v 1 • deriv (Jq 1) t₀ +
              (v 0 • S.christoffel q (α₀ t₀) (Tq t₀) (Jq 0 t₀) +
                v 1 • S.christoffel q (α₀ t₀) (Tq t₀) (Jq 1 t₀)) + a • Tq t₀ := by
              rw [hΓ_eq]; abel
          _ = v 0 • deriv (Jq 0) t₀ + v 0 • S.christoffel q (α₀ t₀) (Tq t₀) (Jq 0 t₀) +
              (v 1 • deriv (Jq 1) t₀ + v 1 • S.christoffel q (α₀ t₀) (Tq t₀) (Jq 1 t₀)) +
                a • Tq t₀ := by
              abel
      rw [hderiv_eq]
      have hTE0 : S.metricInCoord q (φ q) (Tq t₀) (Eq_pt i t₀) = 0 := by
        have hq_base : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
        have hinv (ξ : TangentSpace I q) : e.symmL ℝ q (e.continuousLinearMapAt ℝ q ξ) = ξ := by
          rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
          exact e.symm_apply_apply_mk hq_base ξ
        rw [S.metricInCoord_apply, extChartAt_to_inv q]
        dsimp only [Tq, Eq_pt]; rw [hinv, hinv, S.symm]
        fin_cases i
        · exact (hframe t₀ ht₀).2.2.2.2.2.2.1
        · exact (hframe t₀ ht₀).2.2.2.2.2.2.2.1
      change S.metricInCoord q (φ q) (v 0 • Wq 0 t₀ + v 1 • Wq 1 t₀ + a • Tq t₀) (Eq_pt i t₀) = _
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hTE0, mul_zero, add_zero]
      rw [← hA'_eq_loc t₀ ⟨Metric.mem_ball_self hr_t, ht₀⟩ i 0,
        ← hA'_eq_loc t₀ ⟨Metric.mem_ball_self hr_t, ht₀⟩ i 1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  -- Step 5: Deduce `g(J j t, T t) = 0`, `A' = dA/dt`, `A'' = -R * A` on `[0, b]`.
  have hJT_zero : ∀ t ∈ Icc (0 : ℝ) b, ∀ j : Fin 2, S.g (γ₀ t) (J j t) (T t) = 0 := by
    intro t ht j
    have hconst : S.g (γ₀ t) (J j t) (T t) = S.g (γ₀ 0) (J j 0) (T 0) :=
      (convex_Icc (0 : ℝ) b).is_const_of_fderivWithin_eq_zero
        (fun r hr ↦ ((hlocal_chart r hr).choose_spec.2.2.1 j).differentiableWithinAt)
        (fun r hr ↦ by
          ext
          have hfd := ((hlocal_chart r hr).choose_spec.2.2.1 j).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc hb_pos r hr)
          simp [hfd])
        ht ⟨le_rfl, hb_pos.le⟩
    rw [hconst, hJ0_val j, hT0, hg_tr hγ0_0, S.symm]
    fin_cases j
    · exact hk₀_norm e₁
    · exact hk₀_norm e₂
  have hA_d : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j : Fin 2,
      HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) (Icc 0 b) t :=
    fun t ht i j ↦ (hlocal_chart t ht).choose_spec.2.2.2.1 i j
  have hA'_d : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j : Fin 2,
      HasDerivWithinAt (fun r ↦ A' r i j) (-(R t * A t) i j) (Icc 0 b) t := by
    intro t ht i j
    have h := (hlocal_chart t ht).choose_spec.2.2.2.2.1 i j
    refine h.congr_deriv ?_
    have hfr := hframe t ht
    have hexp := eq_nullFrame_expansion (S := S) hdimM hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1
      hfr.2.2.2.2.1 hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.1
      hfr.2.2.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.2.2 (hJT_zero t ht j)
    have hTT_curv : S.connection.extendCurvature (γ₀ t) (T t) (T t) (T t) = 0 := by
      have ha := S.connection.extendCurvature_antisymm (γ₀ t) (T t) (T t) (T t)
      have h2 : (2 : ℝ) • S.connection.extendCurvature (γ₀ t) (T t) (T t) (T t) = 0 := by
        rw [two_smul]; nth_rw 2 [ha]; exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hexp, S.extendCurvature_add₁, S.extendCurvature_add₁, S.extendCurvature_smul₁,
      S.extendCurvature_smul₁, S.extendCurvature_smul₁, hTT_curv, smul_zero, add_zero,
      map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
    simp only [R, A, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, E_pt,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨hA0, hA'0⟩ := (hlocal_chart 0 ⟨le_rfl, hb_pos.le⟩).choose_spec.2.2.2.2.2.2.1 rfl
  have hR_symm : ∀ t ∈ Icc (0 : ℝ) b, (R t)ᵀ = R t := fun t _ ↦ by
    ext i j
    simp only [Matrix.transpose_apply, R, Matrix.of_apply]
    exact S.g_extendCurvature_tidal_symm (γ₀ t) (E_pt i t) (E_pt j t) (T t)
  have hR_tr : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ (R t).trace := by
    intro t ht
    have hfr := hframe t ht
    have hric_eq := S.ricci_null_frame hdimM hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1
      hfr.2.2.2.2.1 hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.1
      hfr.2.2.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.2.2
    have htr : (R t).trace = S.ricci (γ₀ t) (T t) (T t) := by
      rw [hric_eq, Matrix.trace_fin_two]
      rfl
    rw [htr]
    exact hric (γ₀ t) (T t) (hT_null t ht)
  -- Step 6: Apply Raychaudhuri focusing theorem → take the FIRST focal time `t₁ := sInf Z`.
  have hdet_ex := exists_det_eq_zero_of_jacobi_matrix hA_d hA'_d hA0 (by rwa [hA'0])
    hR_symm hR_tr (by rwa [hA'0, hB0_tr]) (by rwa [hA'0, hB0_tr])
  let Z : Set ℝ := {t ∈ Icc (0 : ℝ) b | (A t).det = 0}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨t', ht', hdet'⟩ := hdet_ex
    exact ⟨t', Ioo_subset_Icc_self ht', hdet'⟩
  have hdet_cont : ContinuousOn (fun r ↦ (A r).det) (Icc 0 b) := by
    have hEq : (fun r ↦ (A r).det) = fun r ↦ A r 0 0 * A r 1 1 - A r 0 1 * A r 1 0 :=
      funext fun r ↦ Matrix.det_fin_two (A r)
    rw [hEq]
    have hAc (i j : Fin 2) : ContinuousOn (fun r ↦ A r i j) (Icc 0 b) :=
      fun r hr ↦ (hA_d r hr i j).continuousWithinAt
    exact ((hAc 0 0).mul (hAc 1 1)).sub ((hAc 0 1).mul (hAc 1 0))
  have hZ_closed : IsClosed Z :=
    hdet_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set t₁ : ℝ := sInf Z
  have hZ_bdd : BddBelow Z := ⟨0, fun t ht ↦ ht.1.1⟩
  have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hpos
    · exfalso
      have h1 := ht₁_mem.2
      rw [← h0, hA0, Matrix.det_one] at h1
      exact one_ne_zero h1
    · exact hpos
  have ht₁_lt_b : t₁ < b := by
    obtain ⟨t', ht', hdet'⟩ := hdet_ex
    exact lt_of_le_of_lt (csInf_le hZ_bdd ⟨Ioo_subset_Icc_self ht', hdet'⟩) ht'.2
  have hdet_ne_before : ∀ t ∈ Ico (0 : ℝ) t₁, (A t).det ≠ 0 := fun t ht h0 ↦
    not_lt.mpr (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_lt_b.le⟩, h0⟩) ht.2
  -- Pick nonzero `v : Fin 2 → ℝ` with `A t₁ *ᵥ v = 0`, and prove `A' t₁ *ᵥ v ≠ 0`.
  obtain ⟨v, hv_ne, hAv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht₁_mem.2
  obtain ⟨r_t, hr_t, _, _, _, _, ⟨R_loc, hR_loc_cont, hR_loc_ode⟩, _, hrescale_loc⟩ :=
    hlocal_chart t₁ ht₁_mem.1
  have hA'v_ne : A' t₁ *ᵥ v ≠ 0 := by
    set a_loc : ℝ := max 0 (t₁ - r_t / 2)
    have ha_lt : a_loc < t₁ := max_lt ht₁_pos (by linarith)
    have ha_sub_Icc : Icc a_loc t₁ ⊆ Icc (0 : ℝ) b :=
      Icc_subset_Icc (le_max_left _ _) ht₁_lt_b.le
    have ha_sub_ball : Icc a_loc t₁ ⊆ Metric.ball t₁ r_t ∩ Icc (0 : ℝ) b := fun r hr ↦ by
      refine ⟨?_, ha_sub_Icc hr⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [le_max_right (0 : ℝ) (t₁ - r_t / 2), hr.1]
    have hxa_ne : A a_loc *ᵥ v ≠ 0 := fun h0 ↦
      hdet_ne_before a_loc ⟨le_max_left _ _,
        ha_lt⟩ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, h0⟩)
    refine deriv_ne_zero_of_local_jacobi ha_lt (x := fun r ↦ A r *ᵥ v) (y := fun r ↦ A' r *ᵥ v)
      (R := R_loc) ?_ ?_ (fun i j ↦ (hR_loc_cont i j).mono ha_sub_ball) hAv0 hxa_ne
    · intro r hr i
      have hEq : (fun s ↦ (A s *ᵥ v) i) = fun s ↦ A s i 0 * v 0 + A s i 1 * v 1 :=
        funext fun s ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hEq]
      refine ((((hA_d r (ha_sub_Icc hr) i 0).mono ha_sub_Icc).mul_const (v 0)).add
        (((hA_d r (ha_sub_Icc hr) i 1).mono ha_sub_Icc).mul_const (v 1))).congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro r hr i
      have hEq : (fun s ↦ (A' s *ᵥ v) i) = fun s ↦ A' s i 0 * v 0 + A' s i 1 * v 1 :=
        funext fun s ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hEq]
      have hode := hR_loc_ode r (ha_sub_ball hr) (hJT_zero r (ha_sub_Icc hr))
      refine ((((hode i 0).mono ha_sub_Icc).mul_const (v 0)).add
        (((hode i 1).mono ha_sub_Icc).mul_const (v 1))).congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  -- Step 7: Rescaled normal future null variation `w₀ s := exp(a*s) • ν (s • (v 0, v 1))`
  -- + `NullVariation.mem_chronologicalFuture_of_focal_point`.
  set J_v : TangentSpace I (γ₀ t₁) := v 0 • J 0 t₁ + v 1 • J 1 t₁
  set a : ℝ := S.g (γ₀ t₁) J_v (L_pt t₁) / t₁
  have hJv_eq : J_v + (a * t₁) • T t₁ = 0 := by
    have hfr := hframe t₁ ht₁_mem.1
    have hJvT : S.g (γ₀ t₁) J_v (T t₁) = 0 := by
      dsimp only [J_v]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        hJT_zero t₁ ht₁_mem.1 0, hJT_zero t₁ ht₁_mem.1 1, mul_zero, add_zero]
    have hexp := eq_nullFrame_expansion (S := S) hdimM hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1
      hfr.2.2.2.2.1 hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.1
      hfr.2.2.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.2.2 hJvT
    have hJvE0 : S.g (γ₀ t₁) J_v (E₀ t₁) = 0 := by
      have h0 := congrFun hAv0 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply, E_pt,
        Matrix.cons_val_zero, Pi.zero_apply] at h0
      dsimp only [J_v]
      rw [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
      linarith
    have hJvE1 : S.g (γ₀ t₁) J_v (E₁ t₁) = 0 := by
      have h1 := congrFun hAv0 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply, E_pt,
        Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
      dsimp only [J_v]
      rw [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
      linarith
    rw [hJvE0, hJvE1, zero_smul, zero_smul, add_zero, zero_add] at hexp
    rw [hexp, ← add_smul]
    have h0 : -S.g (γ₀ t₁) J_v (L_pt t₁) + a * t₁ = 0 := by
      dsimp only [a]; rw [div_mul_cancel₀ _ ht₁_pos.ne']; ring
    rw [h0, zero_smul]
  -- Pick `ε > 0` small enough so `s • (v 0, v 1) ∈ ball 0 ρ₁` AND `exp(a * s) * t ∈ Ut` for all `t
  -- ∈ [0, b]`.
  have hopen_scale : IsOpen {p : ℝ × ℝ | p.1 • ((v 0, v 1) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ρ₁ ∧
      Real.exp (a * p.1) * p.2 ∈ Ut} :=
    (Metric.isOpen_ball.preimage (continuous_fst.smul continuous_const)).inter
      (hUt_open.preimage
        (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_snd)))
  have h0_scale : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) b ⊆
      {p : ℝ × ℝ | p.1 • ((v 0, v 1) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ρ₁ ∧
        Real.exp (a * p.1) * p.2 ∈ Ut} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [mem_singleton_iff] at hs; subst hs
    simp only [mem_ofPred_eq, zero_smul, mul_zero, Real.exp_zero, one_mul]
    exact ⟨Metric.mem_ball_self hρ₁, hIcc_Ut ht⟩
  obtain ⟨Us, Ut', hUs_open, _, h0_Us, hIcc_Ut', hscale_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen_scale h0_scale
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hUs_open (0 : ℝ) (h0_Us (mem_singleton _))
  have hIoo_sub : Ioo (-ε) ε ⊆ Us := fun s hs ↦
    hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
  let c : ℝ → N := fun s ↦ F (s • (v 0, v 1))
  let w₀ : ℝ → TangentBundle I M := fun s ↦
    ⟨(ν (s • (v 0, v 1))).proj, Real.exp (a * s) • (ν (s • (v 0, v 1))).snd⟩
  have hsm_mem (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : s • ((v 0,
    v 1) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ρ₁ := by
    have hp : (s, (0 : ℝ)) ∈ Us ×ˢ Ut' := ⟨hIoo_sub hs, hIcc_Ut' ⟨le_rfl, hb_pos.le⟩⟩
    exact (hscale_sub hp).1
  have hsm_mem_ρ (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : s • ((v 0,
    v 1) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ρ :=
    hρ₁_le (hsm_mem s hs)
  have hc_sm : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ c (Ioo (-ε) ε) :=
    hF_sm.comp (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_id.smul contDiffOn_const))
      fun s hs ↦ hsm_mem_ρ s hs
  have hw₀_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ w₀ (Ioo (-ε) ε) := by
    intro s hs
    have hr : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r ↦ Real.exp (a * r)) s :=
      contMDiffAt_iff_contDiffAt.mpr
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hνs : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ ν (r • (v 0, v 1))) s :=
      (hν_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsm_mem_ρ s hs))).comp s
        (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.smul contDiffAt_const))
    exact (contMDiffAt_smul_tangentBundle hr hνs).contMDiffWithinAt
  have hw₀_0 : w₀ 0 = u₀ 0 := by
    dsimp only [w₀, u₀]
    rw [S.maxGeo_zero, zero_smul, mul_zero, Real.exp_zero, one_smul,
      show (0 : ℝ × ℝ) = (0, 0) from rfl, hν0]
  have hw₀_dom : ∀ s ∈ Ioo (-ε) ε, Icc (0 : ℝ) b ⊆ S.geoDomain (w₀ s) := by
    intro s hs t ht
    have hp : (s, t) ∈ Us ×ˢ Ut' := ⟨hIoo_sub hs, hIcc_Ut' ht⟩
    have h1 := hscale_sub hp
    have hpt : (s • ((v 0, v 1) : ℝ × ℝ), Real.exp (a * s) * t) ∈ Uu ×ˢ Ut := ⟨hρ₁_sub h1.1, h1.2⟩
    have hct : Real.exp (a * s) * t ∈ S.geoDomain (ν (s • (v 0, v 1))) := (hprod_sub hpt).2
    exact (S.maxGeo_smul (ν (s • (v 0, v 1))) (Real.exp (a * s)) t hct).1
  have hw₀_proj : ∀ s ∈ Ioo (-ε) ε, (w₀ s).proj = ι (c s) :=
    fun s hs ↦ hν_proj _ (hsm_mem_ρ s hs)
  have hw₀_null : ∀ s ∈ Ioo (-ε) ε, S.IsFutureNull (w₀ s).proj (w₀ s).snd :=
    fun s hs ↦ S.isFutureNull_smul (Real.exp_pos (a * s)) (hν_null _ (hsm_mem_ρ s hs))
  have hw₀_norm : ∀ (s : ℝ) (hs : s ∈ Ioo (-ε) ε),
      S.IsNormalAt I' ι (c s) (hw₀_proj s hs ▸ (w₀ s).snd) := by
    intro s hs w
    have hpr : (ν (s • (v 0, v 1))).proj = ι (c s) := hw₀_proj s hs
    have hn := hν_norm _ (hsm_mem_ρ s hs) hpr w
    have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁) (r : ℝ) (ξ : TangentSpace I a₂),
        S.g a₂ (h ▸ z) ξ = 0 → S.g a₂ (h ▸ (r • z)) ξ = 0 := by
      rintro _ _ rfl z r ξ h0; rw [map_smul, smul_apply, smul_eq_mul, h0, mul_zero]
    exact haux hpr (ν (s • (v 0, v 1))).snd (Real.exp (a * s)) (mfderiv I' I ι (c s) w) hn
  have hmax_w_eq : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Icc (0 : ℝ) b,
      (S.maxGeo (w₀ s) t).proj = γ_all (s • (v 0, v 1), Real.exp (a * s) * t) := by
    intro s hs t ht
    have hp : (s, t) ∈ Us ×ˢ Ut' := ⟨hIoo_sub hs, hIcc_Ut' ht⟩
    have h1 := hscale_sub hp
    have hpt : (s • ((v 0, v 1) : ℝ × ℝ), Real.exp (a * s) * t) ∈ Uu ×ˢ Ut := ⟨hρ₁_sub h1.1, h1.2⟩
    have hct : Real.exp (a * s) * t ∈ S.geoDomain (ν (s • (v 0, v 1))) := (hprod_sub hpt).2
    have hsm := (S.maxGeo_smul (ν (s • (v 0, v 1))) (Real.exp (a * s)) t hct).2
    change (S.maxGeo ⟨(ν (s • (v 0, v 1))).proj,
      Real.exp (a * s) • (ν (s • (v 0, v 1))).snd⟩ t).proj = _
    rw [hsm]
  have hsum0_e : v 0 • (trivializationAt E (TangentSpace I) (γ₀ t₁)).continuousLinearMapAt ℝ (γ₀ t₁)
    (J 0 t₁) +
      v 1 • (trivializationAt E (TangentSpace I) (γ₀ t₁)).continuousLinearMapAt ℝ (γ₀ t₁) (J 1 t₁) +
      (a * t₁) • (trivializationAt E (TangentSpace I) (γ₀ t₁)).continuousLinearMapAt ℝ (γ₀ t₁)
        (T t₁) = 0 := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, hJv_eq, map_zero]
  obtain ⟨hαv_0, hαv_deriv⟩ := hrescale_loc v a hsum0_e
  have hJ_zero_w : deriv (fun s ↦ extChartAt I (u₀ t₁).proj (S.maxGeo (w₀ s) t₁).proj) 0 = 0 := by
    have hEq : (fun s ↦ extChartAt I (γ₀ t₁) (S.maxGeo (w₀ s) t₁).proj) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ extChartAt I (γ₀ t₁) (γ_all (s • (v 0, v 1), Real.exp (a * s) * t₁)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈
        Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩))
        fun s hs ↦ by
          dsimp only; rw [hmax_w_eq s hs t₁ ht₁_mem.1]
    change deriv (fun s ↦ extChartAt I (γ₀ t₁) (S.maxGeo (w₀ s) t₁).proj) 0 = 0
    rw [hEq.deriv_eq]
    exact hαv_0
  have hDJ_not_prop_w : ∀ k : ℝ,
      deriv (fun t ↦ deriv (fun s ↦ extChartAt I (u₀ t₁).proj (S.maxGeo (w₀ s) t).proj) 0) t₁ ≠
        k • (trivializationAt E (TangentSpace I) (u₀ t₁).proj).continuousLinearMapAt ℝ (u₀ t₁).proj
          (u₀ t₁).snd := by
    intro k hk
    have hEq_t : (fun t ↦ deriv (fun s ↦ extChartAt I (γ₀ t₁) (S.maxGeo (w₀ s) t).proj) 0) =ᶠ[𝓝 t₁]
        fun t ↦
          deriv (fun s ↦ extChartAt I (γ₀ t₁) (γ_all (s • (v 0, v 1), Real.exp (a * s) * t))) 0 :=
          by
      filter_upwards [Icc_mem_nhds ht₁_pos ht₁_lt_b] with t ht
      have hEq_s : (fun s ↦ extChartAt I (γ₀ t₁) (S.maxGeo (w₀ s) t).proj) =ᶠ[𝓝 (0 : ℝ)]
          fun s ↦ extChartAt I (γ₀ t₁) (γ_all (s • (v 0, v 1), Real.exp (a * s) * t)) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈
          Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩))
          fun s hs ↦ by
            dsimp only; rw [hmax_w_eq s hs t ht]
      exact hEq_s.deriv_eq
    have hk' : deriv (fun t ↦ deriv (fun s ↦ extChartAt I (γ₀ t₁)
        (γ_all (s • (v 0, v 1), Real.exp (a * s) * t))) 0) t₁ =
        k • (trivializationAt E (TangentSpace I) (γ₀ t₁)).continuousLinearMapAt ℝ (γ₀ t₁) (T t₁) :=
          by
      rw [← hEq_t.deriv_eq]; exact hk
    apply hA'v_ne
    funext i
    rw [← hαv_deriv i, hk', map_smul, smul_apply, smul_eq_mul]
    set q₁ := γ₀ t₁
    let e₁_tr := trivializationAt E (TangentSpace I) q₁
    have hq₁_base : q₁ ∈ e₁_tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₁
    have hinv (ξ : TangentSpace I q₁) : e₁_tr.symmL ℝ q₁ (e₁_tr.continuousLinearMapAt ℝ q₁ ξ) = ξ :=
      by
      rw [Trivialization.symmL_apply e₁_tr hq₁_base,
        e₁_tr.continuousLinearMapAt_apply_of_mem ℝ hq₁_base]
      exact e₁_tr.symm_apply_apply_mk hq₁_base ξ
    rw [S.metricInCoord_apply, extChartAt_to_inv q₁, hinv, hinv, S.symm]
    fin_cases i <;> dsimp only
    · change k * S.g q₁ (E₀ t₁) (T t₁) = 0
      rw [(hframe t₁ ht₁_mem.1).2.2.2.2.2.2.1, mul_zero]
    · change k * S.g q₁ (E₁ t₁) (T t₁) = 0
      rw [(hframe t₁ ht₁_mem.1).2.2.2.2.2.2.2.1, mul_zero]
  exact S.mem_chronologicalFuture_of_focal_point hι.1 ht₁_pos ht₁_lt_b hε hgeo0 hc_sm hw₀_sm
    hw₀_0 hw₀_proj hw₀_null hw₀_norm hw₀_dom hJ_zero_w hDJ_not_prop_w

end Spacetime

end Lorentzian
