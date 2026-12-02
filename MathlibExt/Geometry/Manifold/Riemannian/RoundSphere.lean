/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The round metric on the unit sphere and stereographic projection

Let `E` be a real inner product space of dimension `n + 1`, and let `ι` be the inclusion of the
unit sphere `sphere (0 : E) 1`, with Mathlib's smooth structure modelled on
`EuclideanSpace ℝ (Fin n)`.

* `roundSphereMetric`: the round metric, i.e. the Riemannian metric on the sphere induced by `ι`.
  It pairs two tangent vectors `ξ` and `η` at `p` to `⟪dι_p ξ, dι_p η⟫`, and is a smooth
  Riemannian metric in the sense of `Bundle.ContMDiffRiemannianMetric`.
* `inner_mvfderiv_stereographic'`: the stereographic projection `stereographic' n v` from a pole
  `v` is conformal on the complement of `v`, with conformal factor
  `stereographicConformalFactor v p = 4 / (1 - ⟪v, p⟫) ^ 2` at `p`:
  `⟪dσ_p ξ, dσ_p η⟫ = 4 / (1 - ⟪v, p⟫) ^ 2 * g_p(ξ, η)`. Mathlib's `stereographic' n v` is twice
  the usual stereographic projection onto the hyperplane orthogonal to `v` (it projects onto the
  tangent plane at `-v`), which accounts for the factor `4` instead of `1`.
* `stereographicPartialDiffeomorph n v`: stereographic projection as a smooth partial
  diffeomorphism from the complement of the pole onto `EuclideanSpace ℝ (Fin n)`.
* `exists_conformal_partialDiffeomorph_roundSphereMetric`: the round sphere is locally conformally
  flat: every point lies in the source of a smooth partial diffeomorphism onto an open subset of
  `EuclideanSpace ℝ (Fin n)` that is conformal with a smooth positive factor.

The smoothness of the round metric comes from `Bundle.ContMDiffRiemannianMetric.ofContMDiffPairing`
and Mathlib's `ContMDiff.mvfderiv`, its positivity from Mathlib's
`injective_mvfderiv_subtypeVal_sphere`. For the conformality, stereographic projection is the
restriction to the sphere of a map defined on the ambient space; its derivative is computed there
and evaluated on tangent vectors of the sphere, which are orthogonal to the base point by
Mathlib's `range_mvfderiv_subtypeVal`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 3: the round metric on the unit sphere, Proposition 3.5 (stereographic
  projection is conformal) and Corollary 3.6 (spheres are locally conformally flat), for the unit
  sphere.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Module Set

open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-! ### The round metric -/

/-- The bilinear form on the tangent space at `p` of the unit sphere induced by the inclusion
`ι`: it pairs `ξ` and `η` to `⟪dι_p ξ, dι_p η⟫`. -/
private def roundSphereBilinForm (p : sphere (0 : E) 1) :
    LinearMap.BilinForm ℝ (TangentSpace (𝓡 n) p) :=
  (innerₗ E).compl₁₂ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p).toLinearMap
    (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p).toLinearMap

private theorem roundSphereBilinForm_apply (p : sphere (0 : E) 1) (ξ η : TangentSpace (𝓡 n) p) :
    roundSphereBilinForm p ξ η =
      ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p ξ,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p η⟫ :=
  rfl

/-- The round metric on the unit sphere of an `n + 1`-dimensional real inner product space: the
smooth Riemannian metric induced by the inclusion `ι` of the sphere, pairing two tangent vectors
`ξ` and `η` at `p` to `⟪dι_p ξ, dι_p η⟫`. Its inner product is given by
`roundSphereMetric_inner_apply`. -/
@[no_expose] def roundSphereMetric :
    Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) p) :=
  .ofContMDiffPairing roundSphereBilinForm
    (fun p ξ η ↦ by simp only [roundSphereBilinForm_apply, real_inner_comm])
    (fun p ξ hξ ↦ by
      rw [roundSphereBilinForm_apply, real_inner_self_pos]
      exact fun h ↦ hξ (injective_mvfderiv_subtypeVal_sphere p (by rw [h, map_zero])))
    (fun X Y ↦ by
      have hι : ContMDiff (𝓡 n) 𝓘(ℝ, E) ω ((↑) : sphere (0 : E) 1 → E) :=
        contMDiff_coe_sphere
      have hX := hι.mvfderiv X.contMDiff (by simp)
      have hY := hι.mvfderiv Y.contMDiff (by simp)
      exact ((innerSL ℝ).contMDiff.comp hX).clm_apply hY)

@[simp]
theorem roundSphereMetric_inner_apply (p : sphere (0 : E) 1) (ξ η : TangentSpace (𝓡 n) p) :
    (roundSphereMetric (E := E)).inner p ξ η =
      ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p ξ,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p η⟫ := by
  unfold roundSphereMetric
  exact Bundle.ContMDiffRiemannianMetric.ofContMDiffPairing_inner_apply _ _ _ _ p ξ η

/-! ### Stereographic projection in the ambient space -/

section Ambient

variable {v : E}

/-- The stereographic projection from `v`, as a map from `E` to `E`. -/
private def stereoAmbient (v x : E) : E :=
  (2 / (1 - ⟪v, x⟫)) • (x - ⟪v, x⟫ • v)

omit [Fact (finrank ℝ E = n + 1)] in
private theorem coe_stereoToFun (hv : ‖v‖ = 1) (x : E) :
    (stereoToFun v x : E) = stereoAmbient v x := by
  simp [stereoToFun_apply, stereoAmbient, Submodule.orthogonalProjectionOnto_orthogonal,
    Submodule.starProjection_singleton, hv]

omit [Fact (finrank ℝ E = n + 1)] in
/-- The derivative of `stereoAmbient v` at a point `x` with `⟪v, x⟫ ≠ 1`. -/
private theorem hasFDerivAt_stereoAmbient {x : E} (hx : ⟪v, x⟫ ≠ 1) :
    HasFDerivAt (stereoAmbient v)
      ((2 / (1 - ⟪v, x⟫)) • (ContinuousLinearMap.id ℝ E - (innerSL ℝ v).smulRight v) +
        (innerSL ℝ v).smulRight ((2 / (1 - ⟪v, x⟫) ^ 2) • (x - ⟪v, x⟫ • v))) x := by
  have h1 : (1 : ℝ) - ⟪v, x⟫ ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hc : HasFDerivAt (fun y : E ↦ 2 / (1 - ⟪v, y⟫))
      ((2 / (1 - ⟪v, x⟫) ^ 2) • innerSL ℝ v) x := by
    have hd : HasFDerivAt (fun y : E ↦ 1 - ⟪v, y⟫) (-innerSL ℝ v) x := by
      simpa using ((innerSL ℝ v).hasFDerivAt (x := x)).const_sub (1 : ℝ)
    have hg := ((hasDerivAt_inv h1).const_mul (2 : ℝ)).comp_hasFDerivAt x hd
    convert hg using 1
    · ext y
      simp [div_eq_mul_inv]
    · ext u
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp
      simp
  have hlin : (fun y : E ↦ ⟪v, y⟫ • v) = ⇑((innerSL ℝ v).smulRight v) := by
    ext y
    simp
  have hP : HasFDerivAt (fun y : E ↦ y - ⟪v, y⟫ • v)
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ v).smulRight v) x := by
    refine (hasFDerivAt_id x).sub ?_
    rw [hlin]
    exact ((innerSL ℝ v).smulRight v).hasFDerivAt
  convert hc.smul hP using 1
  · ext u
    rfl
  · ext u
    simp [smul_smul, mul_comm]

omit [Fact (finrank ℝ E = n + 1)] in
/-- The derivative of the ambient stereographic projection from a unit vector `v`, at a unit vector
`x` with `⟪v, x⟫ ≠ 1`, multiplies inner products of vectors orthogonal to `x` by
`4 / (1 - ⟪v, x⟫) ^ 2`. -/
private theorem inner_stereoAmbient_deriv (hv : ‖v‖ = 1) {x : E} (hx : ‖x‖ = 1)
    (hvx : ⟪v, x⟫ ≠ 1) {u u' : E} (hu : ⟪u, x⟫ = 0) (hu' : ⟪u', x⟫ = 0) :
    ⟪(2 / (1 - ⟪v, x⟫)) • (u - ⟪v, u⟫ • v) + ⟪v, u⟫ • ((2 / (1 - ⟪v, x⟫) ^ 2) •
        (x - ⟪v, x⟫ • v)),
      (2 / (1 - ⟪v, x⟫)) • (u' - ⟪v, u'⟫ • v) + ⟪v, u'⟫ • ((2 / (1 - ⟪v, x⟫) ^ 2) •
        (x - ⟪v, x⟫ • v))⟫ = 4 / (1 - ⟪v, x⟫) ^ 2 * ⟪u, u'⟫ := by
  have h1 : (1 : ℝ) - ⟪v, x⟫ ≠ 0 := sub_ne_zero.2 (Ne.symm hvx)
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hxu : ⟪x, u⟫ = 0 := by rw [real_inner_comm, hu]
  have hxu' : ⟪x, u'⟫ = 0 := by rw [real_inner_comm, hu']
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hvv, hxx, hu, hxu', real_inner_comm v x,
    real_inner_comm v u]
  field_simp
  ring

end Ambient

/-! ### Stereographic projection is conformal -/

/-- Stereographic projection `stereographic' n v` from a pole `v` of the unit sphere of the
`(n + 1)`-dimensional real inner product space `E` is conformal for the round metric on the
complement of `v`: at a point `p ≠ v`, its derivative multiplies the round metric by
`4 / (1 - ⟪v, p⟫) ^ 2`. -/
theorem inner_mvfderiv_stereographic' (v p : sphere (0 : E) 1) (hp : p ≠ v)
    (ξ η : TangentSpace (𝓡 n) p) :
    ⟪mvfderiv (𝓡 n) (stereographic' n v) p ξ, mvfderiv (𝓡 n) (stereographic' n v) p η⟫ =
      4 / (1 - ⟪(v : E), p⟫) ^ 2 * (roundSphereMetric (E := E)).inner p ξ η := by
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have hpn : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hvp : ⟪(v : E), p⟫ ≠ 1 := by
    rw [Ne, inner_eq_one_iff_of_norm_eq_one hv hpn]
    exact fun h ↦ hp (Subtype.ext h.symm)
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  -- The chart is `U ∘ stereoToFun v ∘ ι`.
  have hφ : ⇑(stereographic' n v) =
      (fun x : E ↦ U (stereoToFun (v : E) x)) ∘ ((↑) : sphere (0 : E) 1 → E) := by
    ext x : 1
    simp [stereographic', stereographic_apply, U]
  have hS : DifferentiableAt ℝ (stereoToFun (v : E)) (p : E) :=
    ((contDiffOn_stereoToFun (n := 1)).contDiffAt
      ((isOpen_ne_fun (innerSL ℝ (v : E)).continuous continuous_const).mem_nhds
        hvp)).differentiableAt one_ne_zero
  have hG : DifferentiableAt ℝ (fun x : E ↦ U (stereoToFun (v : E) x)) (p : E) :=
    U.toContinuousLinearEquiv.differentiableAt.comp _ hS
  have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have hderiv (ζ : TangentSpace (𝓡 n) p) :
      mvfderiv (𝓡 n) (stereographic' n v) p ζ =
        U (fderiv ℝ (stereoToFun (v : E)) (p : E)
          (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p ζ)) := by
    have hGd : fderiv ℝ (fun x : E ↦ U (stereoToFun (v : E) x)) (p : E) =
        (U.toContinuousLinearEquiv : (ℝ ∙ (v : E))ᗮ →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
          (fderiv ℝ (stereoToFun (v : E)) (p : E)) :=
      (U.toContinuousLinearEquiv.hasFDerivAt.comp _ hS.hasFDerivAt).fderiv
    rw [hφ, mvfderiv_comp_apply p hG.mdifferentiableAt hι, mvfderiv_eq_fderiv, hGd]
    rfl
  -- The ambient derivative, read in `E`.
  have hT (u : E) : (fderiv ℝ (stereoToFun (v : E)) (p : E) u : E) =
      (2 / (1 - ⟪(v : E), p⟫)) • (u - ⟪(v : E), u⟫ • (v : E)) +
        ⟪(v : E), u⟫ • ((2 / (1 - ⟪(v : E), p⟫) ^ 2) • ((p : E) - ⟪(v : E), p⟫ • (v : E))) := by
    have h1 : HasFDerivAt (fun x : E ↦ (stereoToFun (v : E) x : E))
        ((Submodule.subtypeL _).comp (fderiv ℝ (stereoToFun (v : E)) (p : E))) (p : E) :=
      (Submodule.subtypeL _).hasFDerivAt.comp _ hS.hasFDerivAt
    have h2 : (fun x : E ↦ (stereoToFun (v : E) x : E)) = stereoAmbient (v : E) :=
      funext (coe_stereoToFun hv)
    rw [h2] at h1
    have := congrArg (· u) (h1.unique (hasFDerivAt_stereoAmbient hvp))
    simpa [ContinuousLinearMap.smulRight_apply] using this
  have horth (ζ : TangentSpace (𝓡 n) p) :
      ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p ζ, (p : E)⟫ = 0 := by
    have hmem : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p ζ ∈ (ℝ ∙ (p : E))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n) p]
      exact LinearMap.mem_range_self _ _
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    rw [real_inner_comm]
    exact hmem
  rw [hderiv, hderiv, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner, hT, hT,
    roundSphereMetric_inner_apply]
  exact inner_stereoAmbient_deriv hv hpn hvp (horth ξ) (horth η)

/-! ### Stereographic projection as a partial diffeomorphism -/

variable (n) in
/-- Stereographic projection `stereographic' n v` from a pole `v`, as a smooth partial
diffeomorphism from the complement of `v` in the unit sphere of the `(n + 1)`-dimensional real
inner product space `E` onto `EuclideanSpace ℝ (Fin n)`. -/
def stereographicPartialDiffeomorph (v : sphere (0 : E) 1) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) ∞ where
  toPartialEquiv := (stereographic' n v).toPartialEquiv
  open_source := (stereographic' n v).open_source
  open_target := (stereographic' n v).open_target
  contMDiffOn_toFun :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨v, rfl⟩)
  contMDiffOn_invFun :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨v, rfl⟩)

@[simp]
theorem stereographicPartialDiffeomorph_source (v : sphere (0 : E) 1) :
    (stereographicPartialDiffeomorph n v).source = {v}ᶜ :=
  stereographic'_source v

@[simp]
theorem stereographicPartialDiffeomorph_target (v : sphere (0 : E) 1) :
    (stereographicPartialDiffeomorph n v).target = univ :=
  stereographic'_target v

theorem coe_stereographicPartialDiffeomorph (v : sphere (0 : E) 1) :
    ⇑(stereographicPartialDiffeomorph n v) = stereographic' n v :=
  rfl

/-! ### The round sphere is locally conformally flat -/

omit [Fact (finrank ℝ E = n + 1)] in
private theorem inner_ne_one_of_ne {v p : sphere (0 : E) 1} (hp : p ≠ v) : ⟪(v : E), p⟫ ≠ 1 := by
  rw [Ne, inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere p)]
  exact fun h ↦ hp (Subtype.ext h.symm)

/-- The conformal factor `4 / (1 - ⟪v, p⟫) ^ 2` of stereographic projection from `v` at a point
`p` of the unit sphere. -/
def stereographicConformalFactor (v p : sphere (0 : E) 1) : ℝ :=
  4 / (1 - ⟪(v : E), p⟫) ^ 2

omit [Fact (finrank ℝ E = n + 1)] in
/-- The conformal factor of stereographic projection from `v` is positive away from `v`. -/
theorem stereographicConformalFactor_pos {v p : sphere (0 : E) 1} (hp : p ≠ v) :
    0 < stereographicConformalFactor v p := by
  have hle : ⟪(v : E), p⟫ ≤ 1 := by
    simpa [norm_eq_of_mem_sphere] using real_inner_le_norm (v : E) p
  exact div_pos four_pos (pow_pos (sub_pos.2 (lt_of_le_of_ne hle (inner_ne_one_of_ne hp))) 2)

variable (n) in
/-- The conformal factor of stereographic projection from `v` is smooth on the complement of `v`
in the unit sphere of the `(n + 1)`-dimensional real inner product space `E`. -/
theorem contMDiffOn_stereographicConformalFactor (v : sphere (0 : E) 1) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (stereographicConformalFactor v) {v}ᶜ := by
  have hg : ContDiffOn ℝ ∞ (fun y : E ↦ 4 / (1 - ⟪(v : E), y⟫) ^ 2) {y | ⟪(v : E), y⟫ ≠ 1} :=
    contDiffOn_const.div ((contDiff_const.sub (innerSL ℝ (v : E)).contDiff).pow 2).contDiffOn
      fun y hy ↦ pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hy))
  exact hg.contMDiffOn.comp (contMDiff_coe_sphere.contMDiffOn) fun p hp ↦ inner_ne_one_of_ne hp

/-- The round sphere is locally conformally flat: every point `p` of the unit sphere of the
`(n + 1)`-dimensional real inner product space `E` lies in the source of a smooth partial
diffeomorphism `φ` onto an open subset of `EuclideanSpace ℝ (Fin n)`, together with a function `f`
that is smooth and positive on the source of `φ`, such that
`⟪dφ_x a, dφ_x b⟫ = f x * g_x(a, b)` on the source for the round metric `g`. One can take for `φ`
the stereographic projection from `-p`. -/
theorem exists_conformal_partialDiffeomorph_roundSphereMetric (p : sphere (0 : E) 1) :
    ∃ φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n))
        ∞, p ∈ φ.source ∧
      ∃ f : sphere (0 : E) 1 → ℝ, CMDiff[φ.source] ∞ f ∧ (∀ x ∈ φ.source, 0 < f x) ∧
        ∀ x ∈ φ.source, ∀ a b : TangentSpace (𝓡 n) x,
          ⟪mvfderiv (𝓡 n) φ x a, mvfderiv (𝓡 n) φ x b⟫ =
            f x * (roundSphereMetric (E := E)).inner x a b := by
  refine ⟨stereographicPartialDiffeomorph n (-p), ?_, stereographicConformalFactor (-p), ?_,
    fun x hx ↦ stereographicConformalFactor_pos (by simpa using hx), fun x hx a b ↦ ?_⟩
  · simpa using ne_neg_of_mem_unit_sphere ℝ p
  · simpa using contMDiffOn_stereographicConformalFactor n (-p)
  · rw [coe_stereographicPartialDiffeomorph]
    exact inner_mvfderiv_stereographic' (-p) x (by simpa using hx) a b

end
