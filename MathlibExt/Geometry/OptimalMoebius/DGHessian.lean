/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Scalar functions with degenerate Hessian

Let $\varphi$ be a smooth real function on an open set $O$ of a real normed space, and let
$v, w$ be two vectors such that the Hessian of $\varphi$ restricted to $\operatorname{span}(v, w)$
is degenerate everywhere on $O$:
$D^2\varphi(v, v) \, D^2\varphi(w, w) = D^2\varphi(v, w)^2$.

* `hessian_kernel_line`: if at a point $q$ the vector $v$ spans the kernel
  ($D^2\varphi(v, w) = 0$ and $D^2\varphi(w, w) \ne 0$, which force $D^2\varphi(v, v) = 0$), then
  it stays in the kernel along the line $q + t v$ for all small $t$.
* `hessian_inv_affine`: along a kernel segment, $1 / D^2\varphi(w, w)$ is an affine function of
  the parameter.
* `hessian_bounded_below`: hence $|D^2\varphi(w, w)|$ is bounded away from zero on a bounded kernel
  segment.

These are the analytic facts behind the ruling structure of flat surfaces used in
R. E. Schwartz, *The optimal paper Moebius band*, Ann. of Math. 201 (2025).

## Proof outline

Third and fourth derivatives of $\varphi$ are symmetric. Differentiating the degeneracy identity
once along $w$ gives a linear ODE for $D^2\varphi(v, w)$ along the line $q + t v$, so it vanishes by
Gronwall's inequality. Differentiating twice along $w$ at a kernel point gives
$C'' C = 2 C'^2$ for $C(t) = D^2\varphi(q + t v)(w, w)$, that is $(1 / C)'' = 0$.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of a partial evaluation of a family of continuous linear maps. -/
private lemma fderiv_apply_eval {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → E →L[ℝ] G} {p : E} (hF : DifferentiableAt ℝ F p) (Y X : E) :
    fderiv ℝ (fun p' ↦ F p' Y) p X = fderiv ℝ F p X Y := by
  rw [fderiv_clm_apply hF (differentiableAt_const Y)]
  simp

/-- Two-argument version of `fderiv_apply_eval`. -/
private lemma fderiv_apply_eval₂ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → E →L[ℝ] E →L[ℝ] G} {p : E} (hF : DifferentiableAt ℝ F p) (Y Z X : E) :
    fderiv ℝ (fun p' ↦ F p' Y Z) p X = fderiv ℝ F p X Y Z := by
  rw [fderiv_apply_eval (F := fun p' ↦ F p' Y) (hF.clm_apply (differentiableAt_const Y)),
    fderiv_apply_eval hF]

/-- Three-argument version of `fderiv_apply_eval`. -/
private lemma fderiv_apply_eval₃ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] G} {p : E} (hF : DifferentiableAt ℝ F p) (Y Z W X : E) :
    fderiv ℝ (fun p' ↦ F p' Y Z W) p X = fderiv ℝ F p X Y Z W := by
  rw [fderiv_apply_eval (F := fun p' ↦ F p' Y Z)
      ((hF.clm_apply (differentiableAt_const Y)).clm_apply (differentiableAt_const Z)),
    fderiv_apply_eval₂ hF]

/-- Derivative of a function along the line `s ↦ q + s • X`. -/
private lemma hasDerivAt_line {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {q X : E} {t : ℝ} (hf : DifferentiableAt ℝ f (q + t • X)) :
    HasDerivAt (fun s : ℝ ↦ f (q + s • X)) (fderiv ℝ f (q + t • X) X) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ q + s • X) X t := by
    simpa using ((hasDerivAt_id t).smul_const X).const_add q
  exact hf.hasFDerivAt.comp_hasDerivAt t hl

/-- Derivative of a bilinear-form-valued function, evaluated at `Y, Z`, along a line. -/
private lemma hasDerivAt_line₂ {F : E → E →L[ℝ] E →L[ℝ] ℝ} {q X : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F (q + t • X)) (Y Z : E) :
    HasDerivAt (fun s : ℝ ↦ F (q + s • X) Y Z) (fderiv ℝ F (q + t • X) X Y Z) t := by
  have h := hasDerivAt_line (f := fun p ↦ F p Y Z)
    ((hF.clm_apply (differentiableAt_const Y)).clm_apply (differentiableAt_const Z))
  rwa [fderiv_apply_eval₂ hF] at h

set_option maxSynthPendingDepth 2 in
/-- Derivative of a trilinear-form-valued function, evaluated at `Y, Z, W`, along a line. -/
private lemma hasDerivAt_line₃ {F : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {q X : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F (q + t • X)) (Y Z W : E) :
    HasDerivAt (fun s : ℝ ↦ F (q + s • X) Y Z W) (fderiv ℝ F (q + t • X) X Y Z W) t := by
  have h := hasDerivAt_line (f := fun p ↦ F p Y Z W)
    (((hF.clm_apply (differentiableAt_const Y)).clm_apply (differentiableAt_const Z)).clm_apply
      (differentiableAt_const W))
  rwa [fderiv_apply_eval₃ hF] at h

/-- A function vanishing near `x` has derivative zero at `x`. -/
private lemma deriv_eq_zero_of_eventually {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (h0 : ∀ᶠ s in 𝓝 x, f s = 0) : d = 0 :=
  hf.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0)

/-- The line `s ↦ q + s • X` tends to `q` as `s → 0`. -/
private lemma tendsto_line (q X : E) : Tendsto (fun s : ℝ ↦ q + s • X) (𝓝 0) (𝓝 q) := by
  have : Continuous (fun s : ℝ ↦ q + s • X) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using this.tendsto 0

/-- Gronwall with zero data, forward direction. -/
private lemma gronwall_zero {f f' : ℝ → ℝ} {K r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 r, |f' t| ≤ K * |f t|)
    (h0 : f 0 = 0) : f r = 0 := by
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := K)
    (ε := 0) (a := 0) (b := r)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [h0])
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hb t (Ico_subset_Icc_self ht)) r ⟨hr, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at this
  exact norm_le_zero_iff.1 this

/-- A solution of `|f'| ≤ K |f|` near `0` with `f 0 = 0` vanishes near `0`. -/
private lemma ode_zero {f f' : ℝ → ℝ} {K : ℝ} (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t ∧ |f' t| ≤ K * |f t|) : ∀ᶠ t in 𝓝 0, f t = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  rcases le_total 0 t with htn | htn
  · refine gronwall_zero htn (fun s hs ↦ (hball ?_).1) (fun s hs ↦ (hball ?_).2) h0 <;>
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (hs.2.trans (le_abs_self t)) ht
  · have key := gronwall_zero (f := fun s ↦ f (-s)) (f' := fun s ↦ -f' (-s)) (K := K)
      (neg_nonneg.2 htn)
      (fun s hs ↦ by
        have hs' : dist (-s) 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hs.1]
          exact lt_of_le_of_lt (hs.2.trans (neg_le_abs t)) ht
        convert (hball hs').1.comp s (hasDerivAt_neg s) using 1 <;> simp [Function.comp_def])
      (fun s hs ↦ by
        have hs' : dist (-s) 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hs.1]
          exact lt_of_le_of_lt (hs.2.trans (neg_le_abs t)) ht
        simpa using (hball hs').2)
      (by simpa using h0)
    simpa using key

/-- A function with zero derivative on an open interval is constant there. -/
private lemma const_of_hasDerivAt_zero {f f' : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hd : ∀ t ∈ Ioo s₀ s₁, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Ioo s₀ s₁, f' t = 0) :
    ∃ c, ∀ t ∈ Ioo s₀ s₁, f t = c :=
  isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by simp [(hd t ht).deriv, h0 t ht])

section Smooth

variable {φ : E → ℝ} {O : Set E}

/-- The derivative of a smooth function on an open set is smooth there. -/
private lemma contDiffOn_fderiv_top {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
  hf.fderiv_of_isOpen hO (by simp)

/-- A function smooth on an open set is differentiable at its points. -/
private lemma differentiableAt_of_top {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {p : E} (hp : p ∈ O) :
    DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)

/-- Second derivatives of a smooth function on an open set are symmetric. -/
private lemma symm_of_top {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {p : E} (hp : p ∈ O) (X Y : E) :
    fderiv ℝ (fderiv ℝ f) p X Y = fderiv ℝ (fderiv ℝ f) p Y X :=
  (hf.contDiffAt (hO.mem_nhds hp)).isSymmSndFDerivAt (by simp) X Y

set_option maxSynthPendingDepth 2 in
/-- Symmetry of the third derivative in its last two slots. -/
private lemma third_symm₂₃ (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {p : E} (hp : p ∈ O)
    (X Y Z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p X Y Z = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p X Z Y := by
  have e : (fun p' ↦ fderiv ℝ (fderiv ℝ φ) p' Y Z) =ᶠ[𝓝 p]
      (fun p' ↦ fderiv ℝ (fderiv ℝ φ) p' Z Y) :=
    Filter.eventually_of_mem (hO.mem_nhds hp) (fun p' hp' ↦ symm_of_top hO hφ hp' Y Z)
  have hd := differentiableAt_of_top hO (contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ)) hp
  have := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) X
  rwa [fderiv_apply_eval₂ hd, fderiv_apply_eval₂ hd] at this

set_option maxSynthPendingDepth 2 in
/-- Symmetry of the third derivative in its first two slots. -/
private lemma third_symm₁₂ (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {p : E} (hp : p ∈ O)
    (X Y Z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p X Y Z = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p Y X Z :=
  congrArg (· Z) (symm_of_top hO (contDiffOn_fderiv_top hO hφ) hp X Y)

set_option maxSynthPendingDepth 2 in
/-- Symmetry of the fourth derivative in its first two slots. -/
private lemma fourth_symm₁₂ (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {p : E} (hp : p ∈ O)
    (X Y Z W : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) p X Y Z W =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) p Y X Z W :=
  congrArg (fun L ↦ L Z W)
    (symm_of_top hO (contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ)) hp X Y)

set_option maxSynthPendingDepth 2 in
/-- Symmetry of the fourth derivative in its second and third slots. -/
private lemma fourth_symm₂₃ (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {p : E} (hp : p ∈ O)
    (X Y Z W : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) p X Y Z W =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) p X Z Y W := by
  have e : (fun p' ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p' Y Z W) =ᶠ[𝓝 p]
      (fun p' ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p' Z Y W) :=
    Filter.eventually_of_mem (hO.mem_nhds hp) (fun p' hp' ↦ third_symm₁₂ hO hφ hp' Y Z W)
  have hd := differentiableAt_of_top hO
    (contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ))) hp
  have := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) X
  rwa [fderiv_apply_eval₃ hd, fderiv_apply_eval₃ hd] at this

set_option maxSynthPendingDepth 2 in
/-- Symmetry of the fourth derivative in its last two slots. -/
private lemma fourth_symm₃₄ (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {p : E} (hp : p ∈ O)
    (X Y Z W : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) p X Y Z W =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) p X Y W Z := by
  have e : (fun p' ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p' Y Z W) =ᶠ[𝓝 p]
      (fun p' ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p' Y W Z) :=
    Filter.eventually_of_mem (hO.mem_nhds hp) (fun p' hp' ↦ third_symm₂₃ hO hφ hp' Y Z W)
  have hd := differentiableAt_of_top hO
    (contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ))) hp
  have := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) X
  rwa [fderiv_apply_eval₃ hd, fderiv_apply_eval₃ hd] at this

set_option maxSynthPendingDepth 2 in
/-- The degeneracy identity differentiated once in the direction `X`. -/
private lemma first_order (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {v w : E}
    (hMA : ∀ q ∈ O, fderiv ℝ (fderiv ℝ φ) q v v * fderiv ℝ (fderiv ℝ φ) q w w =
      fderiv ℝ (fderiv ℝ φ) q v w ^ 2) {p : E} (hp : p ∈ O) (X : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p X v v * fderiv ℝ (fderiv ℝ φ) p w w +
      fderiv ℝ (fderiv ℝ φ) p v v * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p X w w -
      2 * fderiv ℝ (fderiv ℝ φ) p v w * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p X v w = 0 := by
  have e : p + (0 : ℝ) • X = p := by simp
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) (p + (0 : ℝ) • X) := by
    rw [e]
    exact differentiableAt_of_top hO (contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ)) hp
  have hA := hasDerivAt_line₂ hd v v
  have hB := hasDerivAt_line₂ hd v w
  have hC := hasDerivAt_line₂ hd w w
  have hf := (hA.mul hC).sub (hB.mul hB)
  rw [e] at hf
  have h0 := deriv_eq_zero_of_eventually hf (by
    filter_upwards [(tendsto_line p X).eventually (hO.mem_nhds hp)] with s hs
    simp only [Pi.mul_apply, Pi.sub_apply]
    linear_combination hMA _ hs)
  linear_combination h0

set_option maxSynthPendingDepth 2 in
/-- The degeneracy identity differentiated twice in the direction `w` at a point where `v`
spans the kernel. -/
private lemma second_order (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {v w : E}
    (hMA : ∀ q ∈ O, fderiv ℝ (fderiv ℝ φ) q v v * fderiv ℝ (fderiv ℝ φ) q w w =
      fderiv ℝ (fderiv ℝ φ) q v w ^ 2) {p : E} (hp : p ∈ O)
    (ha : fderiv ℝ (fderiv ℝ φ) p v v = 0) (hb : fderiv ℝ (fderiv ℝ φ) p v w = 0)
    (hc : fderiv ℝ (fderiv ℝ φ) p w w ≠ 0) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) p w w v v * fderiv ℝ (fderiv ℝ φ) p w w =
      2 * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p w v w ^ 2 := by
  have e : p + (0 : ℝ) • w = p := by simp
  have hD2 := contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) (p + (0 : ℝ) • w) := by
    rw [e]; exact differentiableAt_of_top hO hD2 hp
  have hd3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) (p + (0 : ℝ) • w) := by
    rw [e]; exact differentiableAt_of_top hO (contDiffOn_fderiv_top hO hD2) hp
  have hA := hasDerivAt_line₂ hd2 v v
  have hB := hasDerivAt_line₂ hd2 v w
  have hC := hasDerivAt_line₂ hd2 w w
  have hTA := hasDerivAt_line₃ hd3 w v v
  have hTB := hasDerivAt_line₃ hd3 w v w
  have hTC := hasDerivAt_line₃ hd3 w w w
  have hg := ((hTA.mul hC).add (hA.mul hTC)).sub ((hB.const_mul 2).mul hTB)
  rw [e] at hg
  have h0 := deriv_eq_zero_of_eventually hg (by
    filter_upwards [(tendsto_line p w).eventually (hO.mem_nhds hp)] with s hs
    simpa only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply] using first_order hO hφ hMA hs w)
  have h1 := first_order hO hφ hMA hp w
  rw [ha, hb] at h1
  have hTwvv : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p w v v = 0 := by
    have : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) p w v v * fderiv ℝ (fderiv ℝ φ) p w w = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 this).resolve_right hc
  rw [ha, hb, hTwvv] at h0
  linear_combination h0

end Smooth

set_option maxSynthPendingDepth 2 in
/-- **Kernel lines of a degenerate Hessian.** Let $\varphi$ be smooth on an open set $O$ with
$D^2\varphi(v, v) \, D^2\varphi(w, w) = D^2\varphi(v, w)^2$ on $O$. If $q \in O$,
$D^2\varphi(q)(v, w) = 0$ and $D^2\varphi(q)(w, w) \ne 0$, then for all $t$ near $0$ both
$D^2\varphi(q + t v)(v, v)$ and $D^2\varphi(q + t v)(v, w)$ vanish. -/
theorem hessian_kernel_line {φ : E → ℝ} {O : Set E} {v w : E} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O)
    (hMA : ∀ q ∈ O, fderiv ℝ (fderiv ℝ φ) q v v * fderiv ℝ (fderiv ℝ φ) q w w =
      fderiv ℝ (fderiv ℝ φ) q v w ^ 2)
    {q : E} (hq : q ∈ O)
    (hb : fderiv ℝ (fderiv ℝ φ) q v w = 0)
    (hc : fderiv ℝ (fderiv ℝ φ) q w w ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ (fderiv ℝ φ) (q + t • v) v v = 0 ∧
      fderiv ℝ (fderiv ℝ φ) (q + t • v) v w = 0 := by
  have hD2 := contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ)
  have hD3 := contDiffOn_fderiv_top hO hD2
  have hO' : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ∈ O := (tendsto_line q v).eventually (hO.mem_nhds hq)
  have e : q + (0 : ℝ) • v = q := by simp
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) (q + (0 : ℝ) • v) := by
    rw [e]; exact differentiableAt_of_top hO hD2 hq
  have hd3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) (q + (0 : ℝ) • v) := by
    rw [e]; exact differentiableAt_of_top hO hD3 hq
  have hc0 : fderiv ℝ (fderiv ℝ φ) (q + (0 : ℝ) • v) w w ≠ 0 := by rwa [e]
  obtain ⟨C, hCd⟩ : ∃ C : ℝ → ℝ, C = fun t ↦ fderiv ℝ (fderiv ℝ φ) (q + t • v) w w := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ → ℝ, B = fun t ↦ fderiv ℝ (fderiv ℝ φ) (q + t • v) v w := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : ℝ → ℝ,
    P = fun t ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + t • v) w v w := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ → ℝ,
    R = fun t ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + t • v) w w w := ⟨_, rfl⟩
  have hCc : ContinuousAt C 0 := hCd ▸ (hasDerivAt_line₂ hd2 w w).continuousAt
  have hBc : ContinuousAt B 0 := hBd ▸ (hasDerivAt_line₂ hd2 v w).continuousAt
  have hT1 : ContinuousAt P 0 := hPd ▸ (hasDerivAt_line₃ hd3 w v w).continuousAt
  have hT2 : ContinuousAt R 0 := hRd ▸ (hasDerivAt_line₃ hd3 w w w).continuousAt
  have hc0' : C 0 ≠ 0 := by rw [hCd]; exact hc0
  have hCne : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ (fderiv ℝ φ) (q + t • v) w w ≠ 0 := by
    have := hCc.eventually_ne hc0'
    rwa [hCd] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun t ↦ (2 * P t - B t * R t / C t) / C t := ⟨_, rfl⟩
  have hkc : ContinuousAt k 0 := by
    rw [hk]
    fun_prop (disch := assumption)
  have hK : ∀ᶠ t in 𝓝 (0 : ℝ), |k t| < |k 0| + 1 :=
    ((continuous_abs.tendsto _).comp hkc).eventually_lt_const (lt_add_one _)
  have hB0 : fderiv ℝ (fderiv ℝ φ) (q + (0 : ℝ) • v) v w = 0 := by rwa [e]
  have hBz : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ (fderiv ℝ φ) (q + t • v) v w = 0 := by
    refine ode_zero (f := fun t : ℝ ↦ fderiv ℝ (fderiv ℝ φ) (q + t • v) v w)
      (f' := fun t ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + t • v) v v w) (K := |k 0| + 1) hB0 ?_
    filter_upwards [hO', hCne, hK] with t hOt hCt hKt
    refine ⟨hasDerivAt_line₂ (differentiableAt_of_top hO hD2 hOt) v w, ?_⟩
    have hsym := (third_symm₂₃ hO hφ hOt v v w).trans (third_symm₁₂ hO hφ hOt v w v)
    have h1 := first_order hO hφ hMA hOt w
    have h2 := hMA _ hOt
    have hkey : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + t • v) v v w =
        k t * fderiv ℝ (fderiv ℝ φ) (q + t • v) v w := by
      rw [hsym, hk, hPd, hBd, hRd, hCd]
      field_simp
      linear_combination fderiv ℝ (fderiv ℝ φ) (q + t • v) w w * h1 -
        fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + t • v) w w w * h2
    rw [hkey, abs_mul]
    exact mul_le_mul_of_nonneg_right hKt.le (abs_nonneg _)
  filter_upwards [hBz, hO', hCne] with t hBt hOt hCt
  refine ⟨?_, hBt⟩
  have h2 := hMA _ hOt
  rw [hBt] at h2
  simpa [hCt] using h2

set_option maxSynthPendingDepth 2 in
/-- **The transverse entry along a kernel line.** Let $\varphi$ be smooth on an open set $O$ with
$D^2\varphi(v, v) \, D^2\varphi(w, w) = D^2\varphi(v, w)^2$ on $O$. If for $s_0 < t < s_1$ the
point $q + t v$ lies in $O$, $D^2\varphi(q + t v)(v, v) = D^2\varphi(q + t v)(v, w) = 0$ and
$D^2\varphi(q + t v)(w, w) \ne 0$, then $t \mapsto D^2\varphi(q + t v)(w, w)^{-1}$ is affine on
$(s_0, s_1)$. -/
theorem hessian_inv_affine {φ : E → ℝ} {O : Set E} {v w : E} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O)
    (hMA : ∀ q ∈ O, fderiv ℝ (fderiv ℝ φ) q v v * fderiv ℝ (fderiv ℝ φ) q w w =
      fderiv ℝ (fderiv ℝ φ) q v w ^ 2)
    {q : E} {s₀ s₁ : ℝ}
    (hline : ∀ t ∈ Set.Ioo s₀ s₁, q + t • v ∈ O ∧
      fderiv ℝ (fderiv ℝ φ) (q + t • v) v v = 0 ∧
      fderiv ℝ (fderiv ℝ φ) (q + t • v) v w = 0 ∧
      fderiv ℝ (fderiv ℝ φ) (q + t • v) w w ≠ 0) :
    ∃ α β : ℝ, ∀ t ∈ Set.Ioo s₀ s₁, (fderiv ℝ (fderiv ℝ φ) (q + t • v) w w)⁻¹ = α + β * t := by
  have hD2 := contDiffOn_fderiv_top hO (contDiffOn_fderiv_top hO hφ)
  have hD3 := contDiffOn_fderiv_top hO hD2
  have hC : ∀ t ∈ Ioo s₀ s₁, HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ φ) (q + s • v) w w)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + t • v) v w w) t :=
    fun t ht ↦ hasDerivAt_line₂ (differentiableAt_of_top hO hD2 (hline t ht).1) w w
  have hC' : ∀ t ∈ Ioo s₀ s₁,
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + s • v) v w w)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) (q + t • v) v v w w) t :=
    fun t ht ↦ hasDerivAt_line₃ (differentiableAt_of_top hO hD3 (hline t ht).1) v w w
  have hODE : ∀ t ∈ Ioo s₀ s₁,
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) (q + t • v) v v w w *
        fderiv ℝ (fderiv ℝ φ) (q + t • v) w w =
      2 * fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (q + t • v) v w w ^ 2 := by
    intro t ht
    obtain ⟨hp, ha, hb, hc⟩ := hline t ht
    have h := second_order hO hφ hMA hp ha hb hc
    rwa [fourth_symm₂₃ hO hφ hp w w v v, fourth_symm₁₂ hO hφ hp w v w v,
      fourth_symm₃₄ hO hφ hp v w w v, fourth_symm₂₃ hO hφ hp v w v w,
      third_symm₁₂ hO hφ hp w v w] at h
  obtain ⟨β₀, hβ₀⟩ := const_of_hasDerivAt_zero
    (fun t ht ↦ (hC' t ht).fun_div ((hC t ht).mul (hC t ht))
      (mul_ne_zero (hline t ht).2.2.2 (hline t ht).2.2.2))
    (fun t ht ↦ by
      rw [div_eq_zero_iff]
      left
      simp only [Pi.mul_apply]
      linear_combination fderiv ℝ (fderiv ℝ φ) (q + t • v) w w * hODE t ht)
  obtain ⟨α, hα⟩ := const_of_hasDerivAt_zero
    (fun t ht ↦ ((hC t ht).inv (hline t ht).2.2.2).add ((hasDerivAt_id t).const_mul β₀))
    (fun t ht ↦ by
      have := hβ₀ t ht
      simp only [Pi.mul_apply] at this
      rw [← this]
      field_simp
      ring)
  refine ⟨α, -β₀, fun t ht ↦ ?_⟩
  have := hα t ht
  simp only [Pi.add_apply, Pi.inv_apply, id] at this
  linarith

/-- **The transverse entry is bounded below.** Let $\varphi$ be smooth on an open set $O$ with
$D^2\varphi(v, v)\,D^2\varphi(w, w) = D^2\varphi(v, w)^2$ on $O$. If for $s_0 < t < s_1$ the
point $q + t v$ lies in $O$, $D^2\varphi(q + t v)(v, v) = D^2\varphi(q + t v)(v, w) = 0$ and
$D^2\varphi(q + t v)(w, w) \ne 0$, then there is $\delta > 0$ with
$\delta \le |D^2\varphi(q + t v)(w, w)|$ for every $t \in (s_0, s_1)$. -/
theorem hessian_bounded_below {φ : E → ℝ} {O : Set E} {v w : E} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O)
    (hMA : ∀ q ∈ O, fderiv ℝ (fderiv ℝ φ) q v v * fderiv ℝ (fderiv ℝ φ) q w w =
      fderiv ℝ (fderiv ℝ φ) q v w ^ 2)
    {q : E} {s₀ s₁ : ℝ}
    (hline : ∀ t ∈ Set.Ioo s₀ s₁, q + t • v ∈ O ∧
      fderiv ℝ (fderiv ℝ φ) (q + t • v) v v = 0 ∧
      fderiv ℝ (fderiv ℝ φ) (q + t • v) v w = 0 ∧
      fderiv ℝ (fderiv ℝ φ) (q + t • v) w w ≠ 0) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo s₀ s₁, δ ≤ |fderiv ℝ (fderiv ℝ φ) (q + t • v) w w| := by
  obtain ⟨α, β, hab⟩ := hessian_inv_affine hO hφ hMA hline
  have hM0 : 0 ≤ |α| + |β| * (|s₀| + |s₁|) := by positivity
  refine ⟨(|α| + |β| * (|s₀| + |s₁|) + 1)⁻¹, by positivity, fun t ht ↦ ?_⟩
  have hpos : 0 < |fderiv ℝ (fderiv ℝ φ) (q + t • v) w w| := abs_pos.2 (hline t ht).2.2.2
  have ht' : |t| ≤ |s₀| + |s₁| := abs_le.2
    ⟨by linarith [neg_abs_le s₀, abs_nonneg s₁, ht.1],
      by linarith [le_abs_self s₁, abs_nonneg s₀, ht.2]⟩
  have hle : |fderiv ℝ (fderiv ℝ φ) (q + t • v) w w|⁻¹ ≤ |α| + |β| * (|s₀| + |s₁|) + 1 := by
    rw [← abs_inv, hab t ht]
    calc |α + β * t| ≤ |α| + |β| * |t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |α| + |β| * (|s₀| + |s₁|) := by gcongr
      _ ≤ |α| + |β| * (|s₀| + |s₁|) + 1 := by linarith
  have := inv_anti₀ (inv_pos.2 hpos) hle
  rwa [inv_inv] at this

end MathlibExt.Geometry.OptimalMoebius
