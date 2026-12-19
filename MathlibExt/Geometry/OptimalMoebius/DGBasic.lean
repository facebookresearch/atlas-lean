/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Banach
public import MathlibExt.Geometry.OptimalMoebius.Defs

/-!
# Paper Moebius bands: second derivatives of flat strips

Let $f$ be smooth on the strip $S = [0,1] \times \mathbb{R}$ with isometric derivative. This file
studies the second derivative $D^2 f$ of $f$ within $S$:

* every value $D^2 f(x)(X, Y)$ is normal to the tangent plane `normal_stripHess`;
* the Gauss equation $\langle D^2 f(X,X), D^2 f(Y,Y) \rangle = |D^2 f(X,Y)|^2$
  (`inner_stripHess_gauss`), which makes the second fundamental form degenerate;
* if two independent directions are null for $D^2 f(x)$ then $D^2 f(x) = 0$
  (`stripHess_eq_zero_of_null`);
* consequently a point lying on two different rulings is a flat point
  (`not_mem_nonflatSet_of_rulings`).

Since $D^2 f$ is normal, it is the second fundamental form times the unit normal, so the non-flat
set `nonflatSet f` is where the second fundamental form is nonzero; as the surface is flat, this
is also where its mean curvature is nonzero.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff Topology Set
open MathlibExt.Geometry.OptimalMoebiusWanted.OptimalMoebius

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Second derivative within the strip.** The derivative within the strip of the derivative
within the strip of $f$. -/
noncomputable def stripHess (f : ℝ² → ℝ³) (x : ℝ²) : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ³ :=
  fderivWithin ℝ (fderivWithin ℝ f unitStrip) unitStrip x

/-- **Non-flat points.** The points of the strip where the second derivative of $f$ within the
strip does not vanish. -/
def nonflatSet (f : ℝ² → ℝ³) : Set ℝ² :=
  {x | x ∈ unitStrip ∧ stripHess f x ≠ 0}

/-! ### The strip -/

lemma isClosed_unitStrip : IsClosed unitStrip :=
  isClosed_Icc.preimage (by fun_prop)

lemma interior_unitStrip : interior unitStrip = openStrip := by
  have hsurj : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
    intro r
    exact ⟨EuclideanSpace.single 0 r, by simp⟩
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).isOpenMap hsurj
    ).preimage_interior_eq_interior_preimage (EuclideanSpace.proj 0).continuous (Icc 0 1)
  rw [interior_Icc] at h
  rw [show unitStrip = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Icc 0 1 from rfl, ← h]
  rfl

lemma closure_openStrip : closure openStrip = unitStrip := by
  rw [← interior_unitStrip, convex_unitStrip.closure_interior_eq_closure_of_nonempty_interior,
    isClosed_unitStrip.closure_eq]
  rw [interior_unitStrip]
  exact ⟨!₂[1 / 2, 0], by norm_num [openStrip]⟩

lemma uniqueDiffOn_unitStrip : UniqueDiffOn ℝ unitStrip :=
  uniqueDiffOn_convex convex_unitStrip (by
    rw [interior_unitStrip]; exact ⟨!₂[1 / 2, 0], by norm_num [openStrip]⟩)

/-- If $g$ and $h$ are continuous on the unit strip, take values in a Hausdorff space and agree
on the open strip, then they agree on the unit strip. -/
lemma eqOn_unitStrip_of_openStrip {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g h : ℝ² → Y}
    (hg : ContinuousOn g unitStrip) (hh : ContinuousOn h unitStrip) (heq : EqOn g h openStrip) :
    EqOn g h unitStrip :=
  heq.of_subset_closure hg hh openStrip_subset_unitStrip closure_openStrip.ge

/-! ### Derivatives in the interior -/

variable {f : ℝ² → ℝ³}

lemma fderivWithin_unitStrip_eventuallyEq {x : ℝ²} (hx : x ∈ openStrip) :
    fderivWithin ℝ f unitStrip =ᶠ[𝓝 x] fderiv ℝ f := by
  filter_upwards [mem_openStrip_nhds hx] with y hy
  exact fderivWithin_of_mem_nhds (unitStrip_mem_nhds hy)

lemma fderivWithin_unitStrip_eq {x : ℝ²} (hx : x ∈ openStrip) :
    fderivWithin ℝ f unitStrip x = fderiv ℝ f x :=
  fderivWithin_of_mem_nhds (unitStrip_mem_nhds hx)

lemma stripHess_eq {x : ℝ²} (hx : x ∈ openStrip) :
    stripHess f x = fderiv ℝ (fderiv ℝ f) x := by
  rw [stripHess, fderivWithin_of_mem_nhds (unitStrip_mem_nhds hx)]
  exact (fderivWithin_unitStrip_eventuallyEq hx).fderiv_eq

lemma contDiffAt_of_mem_openStrip (hs : ContDiffOn ℝ ∞ f unitStrip) {x : ℝ²} (hx : x ∈ openStrip) :
    ContDiffAt ℝ ∞ f x :=
  hs.contDiffAt (unitStrip_mem_nhds hx)

lemma continuousOn_fderivWithin_unitStrip (hs : ContDiffOn ℝ ∞ f unitStrip) :
    ContinuousOn (fderivWithin ℝ f unitStrip) unitStrip :=
  hs.continuousOn_fderivWithin uniqueDiffOn_unitStrip (by simp)

lemma continuousOn_stripHess (hs : ContDiffOn ℝ ∞ f unitStrip) :
    ContinuousOn (stripHess f) unitStrip :=
  (hs.fderivWithin uniqueDiffOn_unitStrip (m := 1) (by simp)).continuousOn_fderivWithin
    uniqueDiffOn_unitStrip le_rfl

lemma hasFDerivAt_fderiv (hs : ContDiffOn ℝ ∞ f unitStrip) {x : ℝ²} (hx : x ∈ openStrip) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  ((contDiffAt_of_mem_openStrip hs hx).differentiableAt (by simp)).hasFDerivAt

lemma hasFDerivAt_fderiv_fderiv (hs : ContDiffOn ℝ ∞ f unitStrip) {x : ℝ²} (hx : x ∈ openStrip) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
  (((contDiffAt_of_mem_openStrip hs hx).fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasFDerivAt

lemma hasFDerivAt_fderiv_fderiv_fderiv (hs : ContDiffOn ℝ ∞ f unitStrip) {x : ℝ²}
    (hx : x ∈ openStrip) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) x :=
  ((((contDiffAt_of_mem_openStrip hs hx).fderiv_right (m := 2) (by simp)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

lemma fderiv_fderiv_symm (hs : ContDiffOn ℝ ∞ f unitStrip) {x : ℝ²} (hx : x ∈ openStrip)
    (X Y : ℝ²) : fderiv ℝ (fderiv ℝ f) x X Y = fderiv ℝ (fderiv ℝ f) x Y X :=
  (contDiffAt_of_mem_openStrip hs hx).isSymmSndFDerivAt (by simp) X Y

lemma fderiv_fderiv_fderiv_symm (hs : ContDiffOn ℝ ∞ f unitStrip) {x : ℝ²} (hx : x ∈ openStrip)
    (W X : ℝ²) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x W X = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x X W :=
  ((contDiffAt_of_mem_openStrip hs hx).fderiv_right (m := ∞) (by simp)).isSymmSndFDerivAt
    (by simp) W X

/-- Directional derivative of `q ↦ c q X` for a family of linear maps. -/
private lemma hasFDerivAt_apply₁ {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : E → F →L[ℝ] G} {c' : E →L[ℝ] F →L[ℝ] G} {x : E}
    (hc : HasFDerivAt c c' x) (X : F) :
    HasFDerivAt (fun q => c q X) ((ContinuousLinearMap.apply ℝ G X).comp c') x :=
  (ContinuousLinearMap.apply ℝ G X).hasFDerivAt.comp x hc

/-- Directional derivative of `q ↦ c q X Y` for a family of bilinear maps. -/
private lemma hasFDerivAt_apply₂ {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {c' : E →L[ℝ] F →L[ℝ] G →L[ℝ] H} {x : E}
    (hc : HasFDerivAt c c' x) (X : F) (Y : G) :
    HasFDerivAt (fun q => c q X Y)
      ((ContinuousLinearMap.apply ℝ H Y).comp ((ContinuousLinearMap.apply ℝ _ X).comp c')) x :=
  hasFDerivAt_apply₁ (hasFDerivAt_apply₁ hc X) Y

/-- A linear isometry preserves inner products. -/
private lemma inner_map_map_of_isometry {L : ℝ² →L[ℝ] ℝ³} (hL : Isometry L) (u v : ℝ²) :
    inner ℝ (L u) (L v) = inner ℝ u v := by
  have hn : ∀ x, ‖L x‖ = ‖x‖ := (AddMonoidHomClass.isometry_iff_norm L).1 hL
  let L' : ℝ² →ₗᵢ[ℝ] ℝ³ := ⟨L.toLinearMap, hn⟩
  exact L'.inner_map_map u v

/-! ### Normality and the Gauss equation in the interior -/

section Interior

variable (hs : ContDiffOn ℝ ∞ f unitStrip)
  (hi : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x))
include hs hi

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. At a point $x$ of the
open strip, every second derivative $D^2 f(x)(X, Y)$ is orthogonal to every $Df(x)(Z)$: second
derivatives are normal to the tangent plane. -/
lemma normal_fderiv_fderiv {x : ℝ²} (hx : x ∈ openStrip) (X Y Z : ℝ²) :
    inner ℝ (fderiv ℝ (fderiv ℝ f) x X Y) (fderiv ℝ f x Z) = 0 := by
  -- `T X Y Z = ⟪D²f X Y, Df Z⟫` is symmetric in `X, Y` and antisymmetric in `Y, Z`.
  have key : ∀ X Y Z : ℝ², inner ℝ (fderiv ℝ (fderiv ℝ f) x X Y) (fderiv ℝ f x Z) +
      inner ℝ (fderiv ℝ (fderiv ℝ f) x X Z) (fderiv ℝ f x Y) = 0 := by
    intro X Y Z
    have hD := hasFDerivAt_fderiv_fderiv hs hx
    have h1 := (hasFDerivAt_apply₁ hD Y).inner ℝ (hasFDerivAt_apply₁ hD Z)
    have h2 : HasFDerivAt (fun q => inner ℝ (fderiv ℝ f q Y) (fderiv ℝ f q Z))
        (0 : ℝ² →L[ℝ] ℝ) x := by
      apply (hasFDerivAt_const (inner ℝ Y Z) x).congr_of_eventuallyEq
      filter_upwards [mem_openStrip_nhds hx] with q hq
      rw [← fderivWithin_unitStrip_eq hq]
      exact inner_map_map_of_isometry (hi q (openStrip_subset_unitStrip hq)) Y Z
    have := congrArg (fun L => L X) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.apply_apply, fderivInnerCLM_apply, zero_apply]
      at this
    linarith [real_inner_comm (fderiv ℝ f x Y) (fderiv ℝ (fderiv ℝ f) x X Z)]
  have hsym := fderiv_fderiv_symm hs hx
  have k1 := key X Y Z
  have k2 := key Y X Z
  have k3 := key Z X Y
  rw [hsym Y X] at k2
  rw [hsym Z X, hsym Z Y] at k3
  linarith

/-- **The Gauss equation in the interior, polarized form.** Let $f$ be smooth on the unit strip with
isometric derivative within it. At a point $x$ of the open strip,
$\langle D^2 f(x)(X, Y), D^2 f(x)(W, Z) \rangle = \langle D^2 f(x)(W, Y), D^2 f(x)(X, Z) \rangle$.
-/
lemma gauss_fderiv_fderiv {x : ℝ²} (hx : x ∈ openStrip) (X Y W Z : ℝ²) :
    inner ℝ (fderiv ℝ (fderiv ℝ f) x X Y) (fderiv ℝ (fderiv ℝ f) x W Z) =
      inner ℝ (fderiv ℝ (fderiv ℝ f) x W Y) (fderiv ℝ (fderiv ℝ f) x X Z) := by
  -- Differentiate `⟪D²f X Y, Df Z⟫ = 0` in the direction `W`.
  have hD := hasFDerivAt_fderiv_fderiv hs hx
  have hD3 := hasFDerivAt_fderiv_fderiv_fderiv hs hx
  have deriv0 : ∀ X Y W Z : ℝ²,
      inner ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x W X Y) (fderiv ℝ f x Z) +
        inner ℝ (fderiv ℝ (fderiv ℝ f) x X Y) (fderiv ℝ (fderiv ℝ f) x W Z) = 0 := by
    intro X Y W Z
    have h1 := (hasFDerivAt_apply₂ hD3 X Y).inner ℝ (hasFDerivAt_apply₁ hD Z)
    have h2 : HasFDerivAt (fun q => inner ℝ (fderiv ℝ (fderiv ℝ f) q X Y) (fderiv ℝ f q Z))
        (0 : ℝ² →L[ℝ] ℝ) x := by
      apply (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
      filter_upwards [mem_openStrip_nhds hx] with q hq
      exact normal_fderiv_fderiv hs hi hq X Y Z
    have := congrArg (fun L => L W) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.apply_apply, fderivInnerCLM_apply,
      zero_apply] at this
    linarith
  have e1 := deriv0 X Y W Z
  have e2 := deriv0 W Y X Z
  rw [fderiv_fderiv_fderiv_symm hs hx X W] at e2
  linarith

end Interior

/-! ### Extension to the closed strip -/

section Strip

variable (hs : ContDiffOn ℝ ∞ f unitStrip)
  (hi : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x))
include hs

lemma continuousOn_stripHess_apply₂ (X Y : ℝ²) :
    ContinuousOn (fun q => stripHess f q X Y) unitStrip :=
  ((continuousOn_stripHess hs).clm_apply continuousOn_const).clm_apply continuousOn_const

lemma continuousOn_fderivWithin_apply (Z : ℝ²) :
    ContinuousOn (fun q => fderivWithin ℝ f unitStrip q Z) unitStrip :=
  (continuousOn_fderivWithin_unitStrip hs).clm_apply continuousOn_const

/-- Let $f$ be smooth on the unit strip. At every point of the strip the second derivative of $f$
within the strip is symmetric. -/
lemma stripHess_symm {x : ℝ²} (hx : x ∈ unitStrip) (X Y : ℝ²) :
    stripHess f x X Y = stripHess f x Y X := by
  refine eqOn_unitStrip_of_openStrip (continuousOn_stripHess_apply₂ hs X Y)
    (continuousOn_stripHess_apply₂ hs Y X) (fun q hq => ?_) hx
  simp only [stripHess_eq hq]
  exact fderiv_fderiv_symm hs hq X Y

include hi

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. At every point $x$ of
the strip, every second derivative within the strip $D^2 f(x)(X, Y)$ is orthogonal to every
$Df(x)(Z)$, the derivative being taken within the strip. -/
lemma normal_stripHess {x : ℝ²} (hx : x ∈ unitStrip) (X Y Z : ℝ²) :
    inner ℝ (stripHess f x X Y) (fderivWithin ℝ f unitStrip x Z) = 0 := by
  refine eqOn_unitStrip_of_openStrip (g := fun q => inner ℝ (stripHess f q X Y)
    (fderivWithin ℝ f unitStrip q Z)) (h := fun _ => (0 : ℝ))
    ((continuousOn_stripHess_apply₂ hs X Y).inner (continuousOn_fderivWithin_apply hs Z))
    continuousOn_const (fun q hq => ?_) hx
  simp only [stripHess_eq hq, fderivWithin_unitStrip_eq hq]
  exact normal_fderiv_fderiv hs hi hq X Y Z

/-- **The Gauss equation on the strip.** Let $f$ be smooth on the unit strip with isometric
derivative within it. At every point $x$ of the strip, with second derivatives taken within the
strip,
$\langle D^2 f(x)(X, X), D^2 f(x)(Y, Y) \rangle = \langle D^2 f(x)(X, Y), D^2 f(x)(X, Y) \rangle$.
-/
lemma inner_stripHess_gauss {x : ℝ²} (hx : x ∈ unitStrip) (X Y : ℝ²) :
    inner ℝ (stripHess f x X X) (stripHess f x Y Y) =
      inner ℝ (stripHess f x X Y) (stripHess f x X Y) := by
  refine eqOn_unitStrip_of_openStrip (g := fun q => inner ℝ (stripHess f q X X) (stripHess f q Y Y))
    (h := fun q => inner ℝ (stripHess f q X Y) (stripHess f q X Y))
    ((continuousOn_stripHess_apply₂ hs X X).inner (continuousOn_stripHess_apply₂ hs Y Y))
    ((continuousOn_stripHess_apply₂ hs X Y).inner (continuousOn_stripHess_apply₂ hs X Y))
    (fun q hq => ?_) hx
  simp only [stripHess_eq hq]
  rw [gauss_fderiv_fderiv hs hi hq X X Y Y, fderiv_fderiv_symm hs hq Y X]

end Strip

/-! ### The normal line -/

/-- The orthogonal complement of the image of a linear isometry `ℝ² → ℝ³` is a line. -/
private lemma exists_normal_generator {L : ℝ² →L[ℝ] ℝ³} (hL : Isometry L) :
    ∃ u : ℝ³, ∀ P : ℝ³, (∀ z, inner ℝ P (L z) = 0) → ∃ c : ℝ, P = c • u := by
  set K : Submodule ℝ ℝ³ := (LinearMap.range L.toLinearMap)ᗮ
  have hrange : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hL.injective, finrank_euclideanSpace_fin]
  have hK : Module.finrank ℝ K = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L.toLinearMap)
    rw [hrange, finrank_euclideanSpace_fin] at this
    simp only [K]
    omega
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 hK
  refine ⟨(v : ℝ³), fun P hP => ?_⟩
  have hPK : P ∈ K := by
    rw [Submodule.mem_orthogonal]
    rintro y ⟨z, rfl⟩
    rw [real_inner_comm]
    exact hP z
  obtain ⟨c, hc⟩ := hv ⟨P, hPK⟩
  have := congrArg Subtype.val hc
  exact ⟨c, by simpa using this.symm⟩

/-- Decomposition of a plane vector along two independent vectors. -/
private lemma eq_smul_add_smul_of_det_ne_zero {v w : ℝ²} (hvw : v 0 * w 1 - v 1 * w 0 ≠ 0)
    (X : ℝ²) :
    X = ((X 0 * w 1 - X 1 * w 0) / (v 0 * w 1 - v 1 * w 0)) • v +
      ((v 0 * X 1 - v 1 * X 0) / (v 0 * w 1 - v 1 * w 0)) • w := by
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hvw]
    ring

section Normal

variable (hs : ContDiffOn ℝ ∞ f unitStrip)
  (hi : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x))
include hs hi

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. At every point of the
strip, all second derivatives of $f$ within the strip are multiples of one vector. -/
lemma exists_stripHess_generator {x : ℝ²} (hx : x ∈ unitStrip) :
    ∃ u : ℝ³, ∀ X Y : ℝ², ∃ c : ℝ, stripHess f x X Y = c • u := by
  obtain ⟨u, hu⟩ := exists_normal_generator (hi x hx)
  exact ⟨u, fun X Y => hu _ (normal_stripHess hs hi hx X Y)⟩

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. At every point $x$ of
the strip and for every $m$, the scalar form $B(X, Y) = \langle m, D^2 f(x)(X, Y) \rangle$ (second
derivative within the strip) is degenerate: $B(X, X) \, B(Y, Y) = B(X, Y)^2$. -/
lemma inner_stripHess_det {x : ℝ²} (hx : x ∈ unitStrip) (m : ℝ³) (X Y : ℝ²) :
    inner ℝ m (stripHess f x X X) * inner ℝ m (stripHess f x Y Y) =
      inner ℝ m (stripHess f x X Y) ^ 2 := by
  obtain ⟨u, hu⟩ := exists_stripHess_generator hs hi hx
  obtain ⟨α, hα⟩ := hu X X
  obtain ⟨β, hβ⟩ := hu Y Y
  obtain ⟨ρ, hρ⟩ := hu X Y
  have hg := inner_stripHess_gauss hs hi hx X Y
  rw [hα, hβ, hρ] at hg ⊢
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hg ⊢
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hpos : inner ℝ u u ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; positivity
    have : α * β = ρ * ρ := by
      apply mul_right_cancel₀ hpos; linarith
    linear_combination (inner ℝ m u) ^ 2 * this

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. At a point $x$ of the
strip, if $\langle m, D^2 f(x)(Z, W) \rangle \ne 0$ and $\langle m, D^2 f(x)(X, Y) \rangle = 0$,
then $D^2 f(x)(X, Y) = 0$ (second derivatives within the strip). -/
lemma stripHess_eq_zero_of_inner {x : ℝ²} (hx : x ∈ unitStrip) {m : ℝ³} {X Y Z W : ℝ²}
    (hZW : inner ℝ m (stripHess f x Z W) ≠ 0) (hXY : inner ℝ m (stripHess f x X Y) = 0) :
    stripHess f x X Y = 0 := by
  obtain ⟨u, hu⟩ := exists_stripHess_generator hs hi hx
  obtain ⟨α, hα⟩ := hu X Y
  obtain ⟨γ, hγ⟩ := hu Z W
  rw [hγ, inner_smul_right] at hZW
  rw [hα, inner_smul_right] at hXY
  have hmu : inner ℝ m u ≠ 0 := right_ne_zero_of_mul hZW
  have : α = 0 := by
    rcases mul_eq_zero.1 hXY with h | h
    · exact h
    · exact absurd h hmu
  rw [hα, this, zero_smul]

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. If $x$ is in the
strip and $v, w$ are linearly independent with $D^2 f(x)(v, v) = D^2 f(x)(w, w) = 0$ (second
derivatives within the strip), then $D^2 f(x) = 0$. -/
lemma stripHess_eq_zero_of_null {x : ℝ²} (hx : x ∈ unitStrip) {v w : ℝ²}
    (hvw : v 0 * w 1 - v 1 * w 0 ≠ 0) (hv : stripHess f x v v = 0)
    (hw : stripHess f x w w = 0) : stripHess f x = 0 := by
  have hg := inner_stripHess_gauss hs hi hx v w
  rw [hv, hw, inner_zero_left, eq_comm, inner_self_eq_zero] at hg
  have hwv : stripHess f x w v = 0 := by rw [stripHess_symm hs hx]; exact hg
  refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
  change stripHess f x X Y = 0
  rw [eq_smul_add_smul_of_det_ne_zero hvw X, eq_smul_add_smul_of_det_ne_zero hvw Y]
  simp [hv, hw, hg, hwv]

end Normal

/-! ### Rulings -/

lemma ruling_dir_apply_zero (y₀ y₁ : ℝ) : ((!₂[1, y₁] : ℝ²) - !₂[0, y₀]) 0 = 1 := by simp

lemma ruling_dir_apply_one (y₀ y₁ : ℝ) : ((!₂[1, y₁] : ℝ²) - !₂[0, y₀]) 1 = y₁ - y₀ := by simp

section Ruling

variable (hs : ContDiffOn ℝ ∞ f unitStrip)
include hs

/-- Let $f$ be smooth on the unit strip. If the segment from $(0, y_0)$ to $(1, y_1)$ is a ruling,
then at every point of it with parameter $t \in (0, 1)$ the derivative of $f$ in the direction
$(1, y_1) - (0, y_0)$ is the chord $f(1, y_1) - f(0, y_0)$. -/
lemma fderiv_ruling_dir {y₀ y₁ : ℝ} (hr : IsRuling f y₀ y₁) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t) (!₂[1, y₁] - !₂[0, y₀]) =
      f !₂[1, y₁] - f !₂[0, y₀] := by
  have h1 := (hasFDerivAt_fderiv hs (lineMap_ruling_mem_openStrip ht)).comp_hasDerivAt t
    (AffineMap.hasDerivAt_lineMap (a := (!₂[0, y₀] : ℝ²)) (b := !₂[1, y₁]) (x := t))
  have h2 : HasDerivAt (f ∘ fun s => AffineMap.lineMap (!₂[0, y₀] : ℝ²) !₂[1, y₁] s)
      (f !₂[1, y₁] - f !₂[0, y₀]) t := by
    apply (AffineMap.hasDerivAt_lineMap (a := f !₂[0, y₀]) (b := f !₂[1, y₁]) (x := t)
      ).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    exact hr s (Ioo_subset_Icc_self hs')
  exact h1.unique h2

/-- Let $f$ be smooth on the unit strip. If the segment from $(0, y_0)$ to $(1, y_1)$ is a ruling,
then at every point of it, endpoints included, the second derivative of $f$ within the strip in the
ruling direction vanishes. -/
lemma stripHess_ruling_dir {y₀ y₁ : ℝ} (hr : IsRuling f y₀ y₁) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    stripHess f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t) (!₂[1, y₁] - !₂[0, y₀])
      (!₂[1, y₁] - !₂[0, y₀]) = 0 := by
  set d : ℝ² := !₂[1, y₁] - !₂[0, y₀]
  set ℓ : ℝ → ℝ² := fun s => AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] s
  have hcont : ContinuousOn (fun s => stripHess f (ℓ s) d d) (Icc 0 1) :=
    (continuousOn_stripHess_apply₂ hs d d).comp (AffineMap.lineMap_continuous).continuousOn
      (fun s hs' => lineMap_ruling_mem_unitStrip hs')
  refine (EqOn.of_subset_closure (s := Ioo 0 1) (g := fun _ => (0 : ℝ³)) (fun s hs' => ?_)
    hcont continuousOn_const Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge) ht
  have hmem := lineMap_ruling_mem_openStrip (y₀ := y₀) (y₁ := y₁) hs'
  change stripHess f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] s) d d = 0
  rw [stripHess_eq hmem]
  have h1 := (hasFDerivAt_apply₁ (hasFDerivAt_fderiv_fderiv hs hmem) d).comp_hasDerivAt s
    (AffineMap.hasDerivAt_lineMap (a := (!₂[0, y₀] : ℝ²)) (b := !₂[1, y₁]) (x := s))
  have h2 : HasDerivAt ((fun q => fderiv ℝ f q d) ∘ ℓ) 0 s := by
    apply (hasDerivAt_const s (f !₂[1, y₁] - f !₂[0, y₀])).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr'
    exact fderiv_ruling_dir hs hr hr'
  have := h1.unique h2
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using this

/-- **Two rulings through a point.** Let $f$ be smooth on the unit strip with isometric derivative
within it. A point lying on the segments of two different rulings is not in the non-flat set. -/
theorem not_mem_nonflatSet_of_rulings
    (hi : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x))
    {y₀ y₁ z₀ z₁ : ℝ} (hy : IsRuling f y₀ y₁) (hz : IsRuling f z₀ z₁)
    (hne : (y₀, y₁) ≠ (z₀, z₁)) {p : ℝ²} (hpy : p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁])
    (hpz : p ∈ segment ℝ !₂[0, z₀] !₂[1, z₁]) : p ∉ nonflatSet f := by
  rw [segment_eq_image_lineMap] at hpy hpz
  obtain ⟨t, ht, rfl⟩ := hpy
  obtain ⟨t', ht', heq⟩ := hpz
  have h0 := congrArg (fun q : ℝ² => q 0) heq
  have h1 := congrArg (fun q : ℝ² => q 1) heq
  simp only [lineMap_ruling_apply_zero, lineMap_ruling_apply_one] at h0 h1
  subst h0
  have hdet : (!₂[1, y₁] - !₂[0, y₀] : ℝ²) 0 * (!₂[1, z₁] - !₂[0, z₀] : ℝ²) 1 -
      (!₂[1, y₁] - !₂[0, y₀] : ℝ²) 1 * (!₂[1, z₁] - !₂[0, z₀] : ℝ²) 0 ≠ 0 := by
    simp only [ruling_dir_apply_zero, ruling_dir_apply_one, one_mul, mul_one]
    intro h
    apply hne
    have hd : z₁ - z₀ = y₁ - y₀ := by linarith
    rw [hd] at h1
    have hz0 : z₀ = y₀ := by linarith
    have hz1 : z₁ = y₁ := by linarith
    rw [hz0, hz1]
  rintro ⟨hmem, hne0⟩
  apply hne0
  refine stripHess_eq_zero_of_null hs hi hmem hdet (stripHess_ruling_dir hs hy ht) ?_
  rw [← heq]
  exact stripHess_ruling_dir hs hz ht'

end Ruling

end MathlibExt.Geometry.OptimalMoebius
