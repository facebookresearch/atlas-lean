/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff Topology Set

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Open strip.** The interior $(0,1) \times \mathbb{R}$ of the strip. -/
def openStrip : Set ℝ² :=
  {x | 0 < x 0 ∧ x 0 < 1}

/-- **Second derivative within the strip.** The derivative within the strip of the derivative
within the strip of $f$. -/
noncomputable def stripHess (f : ℝ² → ℝ³) (x : ℝ²) : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ³ :=
  fderivWithin ℝ (fderivWithin ℝ f strip) strip x

/-- **Non-flat points.** The points of the strip where the second derivative of $f$ within the
strip does not vanish. For an isometric immersion this is where the second fundamental form, and
hence the mean curvature, is nonzero. -/
def nonflatSet (f : ℝ² → ℝ³) : Set ℝ² :=
  {x | x ∈ strip ∧ stripHess f x ≠ 0}

/-! ### The strip -/

lemma continuous_coord (i : Fin 2) : Continuous fun x : ℝ² => x i :=
  (EuclideanSpace.proj i).continuous

lemma isOpen_openStrip : IsOpen openStrip := by
  have h1 : IsOpen {x : ℝ² | (0 : ℝ) < x 0} := isOpen_lt continuous_const (continuous_coord 0)
  have h2 : IsOpen {x : ℝ² | x 0 < (1 : ℝ)} := isOpen_lt (continuous_coord 0) continuous_const
  exact h1.inter h2

lemma openStrip_subset_strip : openStrip ⊆ strip :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

lemma isClosed_strip : IsClosed strip :=
  isClosed_Icc.preimage (continuous_coord 0)

lemma convex_strip : Convex ℝ strip := by
  intro x hx y hy a b ha hb hab
  simp only [strip, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  constructor
  · nlinarith [hx.1, hy.1]
  · nlinarith [hx.2, hy.2]

lemma convex_openStrip : Convex ℝ openStrip := by
  intro x hx y hy a b ha hb hab
  simp only [openStrip, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  have hab' : 0 < a ∨ 0 < b := by
    by_contra h
    simp only [not_or, not_lt] at h
    linarith
  rcases hab' with h | h
  · constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]
  · constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]

lemma mem_openStrip_nhds {x : ℝ²} (hx : x ∈ openStrip) : openStrip ∈ 𝓝 x :=
  isOpen_openStrip.mem_nhds hx

lemma strip_mem_nhds {x : ℝ²} (hx : x ∈ openStrip) : strip ∈ 𝓝 x :=
  Filter.mem_of_superset (mem_openStrip_nhds hx) openStrip_subset_strip

lemma interior_strip : interior strip = openStrip := by
  have hsurj : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
    intro r
    exact ⟨EuclideanSpace.single 0 r, by simp⟩
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).isOpenMap hsurj
    ).preimage_interior_eq_interior_preimage (EuclideanSpace.proj 0).continuous (Icc 0 1)
  rw [interior_Icc] at h
  rw [show strip = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Icc 0 1 from rfl, ← h]
  rfl

lemma closure_openStrip : closure openStrip = strip := by
  rw [← interior_strip, convex_strip.closure_interior_eq_closure_of_nonempty_interior,
    isClosed_strip.closure_eq]
  rw [interior_strip]
  exact ⟨!₂[1 / 2, 0], by norm_num [openStrip]⟩

lemma uniqueDiffOn_strip : UniqueDiffOn ℝ strip :=
  uniqueDiffOn_convex convex_strip (by
    rw [interior_strip]; exact ⟨!₂[1 / 2, 0], by norm_num [openStrip]⟩)

/-- A continuous identity on the strip follows from the same identity on the open strip. -/
lemma eqOn_strip_of_openStrip {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g h : ℝ² → Y}
    (hg : ContinuousOn g strip) (hh : ContinuousOn h strip) (heq : EqOn g h openStrip) :
    EqOn g h strip :=
  heq.of_subset_closure hg hh openStrip_subset_strip closure_openStrip.ge

/-! ### Derivatives in the interior -/

variable {f : ℝ² → ℝ³}

lemma fderivWithin_strip_eventuallyEq {x : ℝ²} (hx : x ∈ openStrip) :
    fderivWithin ℝ f strip =ᶠ[𝓝 x] fderiv ℝ f := by
  filter_upwards [mem_openStrip_nhds hx] with y hy
  exact fderivWithin_of_mem_nhds (strip_mem_nhds hy)

lemma fderivWithin_strip_eq {x : ℝ²} (hx : x ∈ openStrip) :
    fderivWithin ℝ f strip x = fderiv ℝ f x :=
  fderivWithin_of_mem_nhds (strip_mem_nhds hx)

lemma stripHess_eq {x : ℝ²} (hx : x ∈ openStrip) :
    stripHess f x = fderiv ℝ (fderiv ℝ f) x := by
  rw [stripHess, fderivWithin_of_mem_nhds (strip_mem_nhds hx)]
  exact (fderivWithin_strip_eventuallyEq hx).fderiv_eq

lemma contDiffAt_of_mem_openStrip (hs : ContDiffOn ℝ ∞ f strip) {x : ℝ²} (hx : x ∈ openStrip) :
    ContDiffAt ℝ ∞ f x :=
  hs.contDiffAt (strip_mem_nhds hx)

lemma continuousOn_fderivWithin_strip (hs : ContDiffOn ℝ ∞ f strip) :
    ContinuousOn (fderivWithin ℝ f strip) strip :=
  hs.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)

lemma continuousOn_stripHess (hs : ContDiffOn ℝ ∞ f strip) :
    ContinuousOn (stripHess f) strip :=
  (hs.fderivWithin uniqueDiffOn_strip (m := 1) (by simp)).continuousOn_fderivWithin
    uniqueDiffOn_strip le_rfl

lemma hasFDerivAt_fderiv (hs : ContDiffOn ℝ ∞ f strip) {x : ℝ²} (hx : x ∈ openStrip) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  ((contDiffAt_of_mem_openStrip hs hx).differentiableAt (by simp)).hasFDerivAt

lemma hasFDerivAt_fderiv_fderiv (hs : ContDiffOn ℝ ∞ f strip) {x : ℝ²} (hx : x ∈ openStrip) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
  (((contDiffAt_of_mem_openStrip hs hx).fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasFDerivAt

lemma hasFDerivAt_fderiv_fderiv_fderiv (hs : ContDiffOn ℝ ∞ f strip) {x : ℝ²}
    (hx : x ∈ openStrip) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) x :=
  ((((contDiffAt_of_mem_openStrip hs hx).fderiv_right (m := 2) (by simp)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

lemma fderiv_fderiv_symm (hs : ContDiffOn ℝ ∞ f strip) {x : ℝ²} (hx : x ∈ openStrip)
    (X Y : ℝ²) : fderiv ℝ (fderiv ℝ f) x X Y = fderiv ℝ (fderiv ℝ f) x Y X :=
  (contDiffAt_of_mem_openStrip hs hx).isSymmSndFDerivAt (by simp) X Y

lemma fderiv_fderiv_fderiv_symm (hs : ContDiffOn ℝ ∞ f strip) {x : ℝ²} (hx : x ∈ openStrip)
    (W X : ℝ²) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x W X = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x X W :=
  ((contDiffAt_of_mem_openStrip hs hx).fderiv_right (m := ∞) (by simp)).isSymmSndFDerivAt
    (by simp) W X

/-- Directional derivative of `q ↦ c q X` for a family of linear maps. -/
lemma hasFDerivAt_apply₁ {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : E → F →L[ℝ] G} {c' : E →L[ℝ] F →L[ℝ] G} {x : E}
    (hc : HasFDerivAt c c' x) (X : F) :
    HasFDerivAt (fun q => c q X) ((ContinuousLinearMap.apply ℝ G X).comp c') x :=
  (ContinuousLinearMap.apply ℝ G X).hasFDerivAt.comp x hc

/-- Directional derivative of `q ↦ c q X Y` for a family of bilinear maps. -/
lemma hasFDerivAt_apply₂ {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {c' : E →L[ℝ] F →L[ℝ] G →L[ℝ] H} {x : E}
    (hc : HasFDerivAt c c' x) (X : F) (Y : G) :
    HasFDerivAt (fun q => c q X Y)
      ((ContinuousLinearMap.apply ℝ H Y).comp ((ContinuousLinearMap.apply ℝ _ X).comp c')) x :=
  hasFDerivAt_apply₁ (hasFDerivAt_apply₁ hc X) Y

/-- A linear isometry preserves inner products. -/
lemma inner_map_map_of_isometry {L : ℝ² →L[ℝ] ℝ³} (hL : Isometry L) (u v : ℝ²) :
    inner ℝ (L u) (L v) = inner ℝ u v := by
  have hn : ∀ x, ‖L x‖ = ‖x‖ := (AddMonoidHomClass.isometry_iff_norm L).1 hL
  let L' : ℝ² →ₗᵢ[ℝ] ℝ³ := ⟨L.toLinearMap, hn⟩
  exact L'.inner_map_map u v

/-! ### Normality and the Gauss equation in the interior -/

section Interior

variable (hs : ContDiffOn ℝ ∞ f strip)
  (hi : ∀ x ∈ strip, Isometry (fderivWithin ℝ f strip x))
include hs hi

/-- In the interior, second derivatives are normal to the tangent plane. -/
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
      rw [← fderivWithin_strip_eq hq]
      exact inner_map_map_of_isometry (hi q (openStrip_subset_strip hq)) Y Z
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

/-- The Gauss equation in the interior, in polarized form. -/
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

variable (hs : ContDiffOn ℝ ∞ f strip)
  (hi : ∀ x ∈ strip, Isometry (fderivWithin ℝ f strip x))
include hs

lemma continuousOn_stripHess_apply₂ (X Y : ℝ²) :
    ContinuousOn (fun q => stripHess f q X Y) strip :=
  ((continuousOn_stripHess hs).clm_apply continuousOn_const).clm_apply continuousOn_const

lemma continuousOn_fderivWithin_apply (Z : ℝ²) :
    ContinuousOn (fun q => fderivWithin ℝ f strip q Z) strip :=
  (continuousOn_fderivWithin_strip hs).clm_apply continuousOn_const

/-- Second derivatives within the strip are symmetric. -/
lemma stripHess_symm {x : ℝ²} (hx : x ∈ strip) (X Y : ℝ²) :
    stripHess f x X Y = stripHess f x Y X := by
  refine eqOn_strip_of_openStrip (continuousOn_stripHess_apply₂ hs X Y)
    (continuousOn_stripHess_apply₂ hs Y X) (fun q hq => ?_) hx
  simp only [stripHess_eq hq]
  exact fderiv_fderiv_symm hs hq X Y

include hi

/-- Second derivatives within the strip are normal to the tangent plane. -/
lemma normal_stripHess {x : ℝ²} (hx : x ∈ strip) (X Y Z : ℝ²) :
    inner ℝ (stripHess f x X Y) (fderivWithin ℝ f strip x Z) = 0 := by
  refine eqOn_strip_of_openStrip (g := fun q => inner ℝ (stripHess f q X Y)
    (fderivWithin ℝ f strip q Z)) (h := fun _ => (0 : ℝ))
    ((continuousOn_stripHess_apply₂ hs X Y).inner (continuousOn_fderivWithin_apply hs Z))
    continuousOn_const (fun q hq => ?_) hx
  simp only [stripHess_eq hq, fderivWithin_strip_eq hq]
  exact normal_fderiv_fderiv hs hi hq X Y Z

/-- The Gauss equation on the strip. -/
lemma inner_stripHess_gauss {x : ℝ²} (hx : x ∈ strip) (X Y : ℝ²) :
    inner ℝ (stripHess f x X X) (stripHess f x Y Y) =
      inner ℝ (stripHess f x X Y) (stripHess f x X Y) := by
  refine eqOn_strip_of_openStrip (g := fun q => inner ℝ (stripHess f q X X) (stripHess f q Y Y))
    (h := fun q => inner ℝ (stripHess f q X Y) (stripHess f q X Y))
    ((continuousOn_stripHess_apply₂ hs X X).inner (continuousOn_stripHess_apply₂ hs Y Y))
    ((continuousOn_stripHess_apply₂ hs X Y).inner (continuousOn_stripHess_apply₂ hs X Y))
    (fun q hq => ?_) hx
  simp only [stripHess_eq hq]
  rw [gauss_fderiv_fderiv hs hi hq X X Y Y, fderiv_fderiv_symm hs hq Y X]

end Strip

/-! ### The normal line -/

/-- The orthogonal complement of the image of a linear isometry `ℝ² → ℝ³` is a line. -/
lemma exists_normal_generator {L : ℝ² →L[ℝ] ℝ³} (hL : Isometry L) :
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
lemma eq_smul_add_smul_of_det_ne_zero {v w : ℝ²} (hvw : v 0 * w 1 - v 1 * w 0 ≠ 0) (X : ℝ²) :
    X = ((X 0 * w 1 - X 1 * w 0) / (v 0 * w 1 - v 1 * w 0)) • v +
      ((v 0 * X 1 - v 1 * X 0) / (v 0 * w 1 - v 1 * w 0)) • w := by
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hvw]
    ring

section Normal

variable (hs : ContDiffOn ℝ ∞ f strip)
  (hi : ∀ x ∈ strip, Isometry (fderivWithin ℝ f strip x))
include hs hi

/-- All second derivatives at a strip point are multiples of one vector. -/
lemma exists_stripHess_generator {x : ℝ²} (hx : x ∈ strip) :
    ∃ u : ℝ³, ∀ X Y : ℝ², ∃ c : ℝ, stripHess f x X Y = c • u := by
  obtain ⟨u, hu⟩ := exists_normal_generator (hi x hx)
  exact ⟨u, fun X Y => hu _ (normal_stripHess hs hi hx X Y)⟩

/-- The scalar second fundamental form `⟪m, D²f⟫` is degenerate: its determinant vanishes. -/
lemma inner_stripHess_det {x : ℝ²} (hx : x ∈ strip) (m : ℝ³) (X Y : ℝ²) :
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

/-- A second derivative whose pairing with `m` vanishes is zero, provided some second derivative
at the same point pairs nontrivially with `m`. -/
lemma stripHess_eq_zero_of_inner {x : ℝ²} (hx : x ∈ strip) {m : ℝ³} {X Y Z W : ℝ²}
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

/-- If two independent directions are null for the second derivative at a strip point, then the
whole second derivative vanishes there. -/
lemma stripHess_eq_zero_of_null {x : ℝ²} (hx : x ∈ strip) {v w : ℝ²}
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

lemma lineMap_ruling_apply_zero (y₀ y₁ t : ℝ) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) 0 = t := by
  simp [AffineMap.lineMap_apply_module]

lemma lineMap_ruling_apply_one (y₀ y₁ t : ℝ) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) 1 = y₀ + t * (y₁ - y₀) := by
  simp [AffineMap.lineMap_apply_module]
  ring

lemma lineMap_ruling_mem_strip {y₀ y₁ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) ∈ strip := by
  simpa [strip, lineMap_ruling_apply_zero] using ht

lemma lineMap_ruling_mem_openStrip {y₀ y₁ t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) ∈ openStrip := by
  simpa [openStrip, lineMap_ruling_apply_zero] using ht

lemma ruling_dir_apply_zero (y₀ y₁ : ℝ) : ((!₂[1, y₁] : ℝ²) - !₂[0, y₀]) 0 = 1 := by simp

lemma ruling_dir_apply_one (y₀ y₁ : ℝ) : ((!₂[1, y₁] : ℝ²) - !₂[0, y₀]) 1 = y₁ - y₀ := by simp

/-- Derivative of a line through two points. -/
lemma hasDerivAt_lineMap' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E)
    (t : ℝ) : HasDerivAt (fun s : ℝ => AffineMap.lineMap a b s) (b - a) t := by
  have h : (fun s : ℝ => AffineMap.lineMap a b s) = fun s => s • (b - a) + a := by
    funext s
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (b - a)).add_const a

section Ruling

variable (hs : ContDiffOn ℝ ∞ f strip)
include hs

/-- Along the open part of a ruling, the derivative in the ruling direction is the chord. -/
lemma fderiv_ruling_dir {y₀ y₁ : ℝ} (hr : IsRuling f y₀ y₁) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t) (!₂[1, y₁] - !₂[0, y₀]) =
      f !₂[1, y₁] - f !₂[0, y₀] := by
  have h1 := (hasFDerivAt_fderiv hs (lineMap_ruling_mem_openStrip ht)).comp_hasDerivAt t
    (hasDerivAt_lineMap' (!₂[0, y₀] : ℝ²) !₂[1, y₁] t)
  have h2 : HasDerivAt (f ∘ fun s => AffineMap.lineMap (!₂[0, y₀] : ℝ²) !₂[1, y₁] s)
      (f !₂[1, y₁] - f !₂[0, y₀]) t := by
    apply (hasDerivAt_lineMap' (f !₂[0, y₀]) (f !₂[1, y₁]) t).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    exact hr s (Ioo_subset_Icc_self hs')
  exact h1.unique h2

/-- On a ruling, the second derivative in the ruling direction vanishes, endpoints included. -/
lemma stripHess_ruling_dir {y₀ y₁ : ℝ} (hr : IsRuling f y₀ y₁) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    stripHess f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t) (!₂[1, y₁] - !₂[0, y₀])
      (!₂[1, y₁] - !₂[0, y₀]) = 0 := by
  set d : ℝ² := !₂[1, y₁] - !₂[0, y₀]
  set ℓ : ℝ → ℝ² := fun s => AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] s
  have hcont : ContinuousOn (fun s => stripHess f (ℓ s) d d) (Icc 0 1) :=
    (continuousOn_stripHess_apply₂ hs d d).comp (AffineMap.lineMap_continuous).continuousOn
      (fun s hs' => lineMap_ruling_mem_strip hs')
  refine (EqOn.of_subset_closure (s := Ioo 0 1) (g := fun _ => (0 : ℝ³)) (fun s hs' => ?_)
    hcont continuousOn_const Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge) ht
  have hmem := lineMap_ruling_mem_openStrip (y₀ := y₀) (y₁ := y₁) hs'
  change stripHess f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] s) d d = 0
  rw [stripHess_eq hmem]
  have h1 := (hasFDerivAt_apply₁ (hasFDerivAt_fderiv_fderiv hs hmem) d).comp_hasDerivAt s
    (hasDerivAt_lineMap' (!₂[0, y₀] : ℝ²) !₂[1, y₁] s)
  have h2 : HasDerivAt ((fun q => fderiv ℝ f q d) ∘ ℓ) 0 s := by
    apply (hasDerivAt_const s (f !₂[1, y₁] - f !₂[0, y₀])).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr'
    exact fderiv_ruling_dir hs hr hr'
  have := h1.unique h2
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using this

/-- **Two rulings through a point.** A point lying on two different rulings is a flat point. -/
theorem not_mem_nonflatSet_of_rulings (hi : ∀ x ∈ strip, Isometry (fderivWithin ℝ f strip x))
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
