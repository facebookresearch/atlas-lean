/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Lorentzian
public import MathlibExt.Geometry.Manifold.Lorentzian.Causal
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import MathlibExt.Geometry.Manifold.Riemannian.LeviCivita
public import MathlibExt.Geometry.Manifold.Riemannian.LeviCivitaVectorSpace

/-!
# Minkowski space as a spacetime

Non-vacuity tests for `MathlibExt.Geometry.Manifold.Lorentzian`: four-dimensional Minkowski space
`ℝ^{1,3}`, with metric `η = -dx₀² + dx₁² + dx₂² + dx₃²`, its flat connection and the time
orientation `∂₀`, is a `Spacetime` satisfying null convergence. It has future null vectors, and
every such initial velocity extends along a straight geodesic for all future affine parameters.
Thus the incompleteness conclusion of Penrose's theorem is not automatic. Straight timelike lines
are inextendible future-directed timelike curves, so the empty set is not a Cauchy hypersurface.
-/

@[expose] public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace MathlibExtTest.Geometry.Manifold.Lorentzian.Minkowski

open _root_.Lorentzian ContinuousLinearMap

/-- The model space `ℝ⁴` of Minkowski space. -/
abbrev F : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit vector `∂₀` of the time direction. -/
def e₀ : F := EuclideanSpace.single 0 1

/-- The unit vector `∂₁` of the first space direction. -/
def e₁ : F := EuclideanSpace.single 1 1

/-- Split the first coordinate off `ℝ⁴` to use the time–space model of Minkowski space. -/
def splitTimeSpace : F ≃ₗ[ℝ] MathlibExt.Hyperbolic.Minkowski 3 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 3)).toLinearEquiv.trans
    ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearEquiv.prodCongr (.refl ℝ _))

/-- The pullback of `MathlibExt.Hyperbolic.lorentzForm` to the `ℝ⁴` spacetime chart. -/
def η : F →L[ℝ] F →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (MathlibExt.Hyperbolic.lorentzForm.comp splitTimeSpace.toLinearMap splitTimeSpace.toLinearMap))

lemma η_apply (v w : F) : η v w = inner ℝ v w - 2 * (v 0 * w 0) := by
  change MathlibExt.Hyperbolic.lorentzForm (splitTimeSpace v) (splitTimeSpace w) = _
  rw [MathlibExt.Hyperbolic.lorentzForm_eq_sum, PiLp.inner_apply, Fin.sum_univ_four,
    Fin.sum_univ_three]
  change -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) = _
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `η` as a bilinear form on the tangent space of `ℝ⁴` at `x`. -/
def ηT (x : F) : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ := η

/-- `∂₀` as a tangent vector of `ℝ⁴` at `x`. -/
def e₀T (x : F) : TangentSpace 𝓘(ℝ, F) x := e₀

lemma η_symm (v w : F) : η v w = η w v :=
  MathlibExt.Hyperbolic.lorentzForm_comm (splitTimeSpace v) (splitTimeSpace w)

lemma η_e₀_left (w : F) : η e₀ w = - w 0 := by
  rw [η_apply, e₀, EuclideanSpace.inner_single_left]
  simp
  ring

lemma η_e₀_e₀ : η e₀ e₀ = -1 := by
  rw [η_e₀_left, e₀]
  simp

lemma η_e₁_e₁ : η e₁ e₁ = 1 := by
  rw [η_apply, e₁, EuclideanSpace.inner_single_left]
  simp

lemma η_e₀_e₁ : η e₀ e₁ = 0 := by
  rw [η_e₀_left, e₁]
  simp

/-- The Minkowski metric is a smooth Lorentzian metric on `ℝ⁴`. -/
def minkowskiMetric : LorentzianMetric 𝓘(ℝ, F) F where
  g := ηT
  symm _ := η_symm
  exists_timelike_posDef _ := by
    have ht : MathlibExt.Hyperbolic.IsTimelike (splitTimeSpace e₀) := by
      change η e₀ e₀ < 0
      rw [η_e₀_e₀]
      norm_num
    exact ⟨e₀, ht, fun w hw hne ↦ ht.isSpacelike_of_orthogonal
      (splitTimeSpace.map_ne_zero_iff.mpr hne) hw⟩
  contMDiff := by
    intro x
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := η)
    ext v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp only [ηT, Trivialization.linearMapAt_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
      ← Trivialization.symmL_apply (R := ℝ) _ (by simp), TangentBundle.symmL_model_space,
      ite_eq_left (by simp)]
    rfl

lemma η_deriv (a b : F) (A B : F →L[ℝ] F) (v : F) :
    (η a ∘L B + (η ∘L A).flip b) v = η (A v) b + η a (B v) := by
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

/-- A vector field on `ℝ⁴` differentiable at `x` as a section of the tangent bundle is
differentiable at `x` as a map `ℝ⁴ → ℝ⁴`. -/
lemma differentiableAt_of_mdiffAt {Y : Π y : F, TangentSpace 𝓘(ℝ, F) y} {x : F}
    (h : MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (Y y)) x) :
    DifferentiableAt ℝ (fun y ↦ (Y y : F)) x := by
  have hx : x ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).baseSet := by simp
  rw [(trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).mdifferentiableAt_section_iff 𝓘(ℝ, F) Y hx]
    at h
  simp only [trivializationAt_model_space_apply] at h
  exact mdifferentiableAt_iff_differentiableAt.mp h

/-- Four-dimensional Minkowski space as a spacetime: the Minkowski metric, the flat connection
(the Levi-Civita connection of the Euclidean structure of `ℝ⁴`, which is the Fréchet derivative)
and the time orientation `∂₀`. -/
def minkowski : Spacetime 𝓘(ℝ, F) F where
  toLorentzianMetric := minkowskiMetric
  connection := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F
  connection_contMDiff := by
    open MathlibExt.Geometry.LeviCivitaWanted.Geometry.LeviCivita in
    exact contMDiffCovariantDerivative_leviCivitaConnection
  torsion_eq_zero x :=
    congrFun (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, F) (M := F)) x
  metric_compatible Y Z x hY hZ v := by
    rw [CovariantDerivative.leviCivitaConnection_vectorSpace_apply hY,
      CovariantDerivative.leviCivitaConnection_vectorSpace_apply hZ, mfderiv_eq_fderiv]
    have hY' := (differentiableAt_of_mdiffAt hY).hasFDerivAt
    have hZ' := (differentiableAt_of_mdiffAt hZ).hasFDerivAt
    have hη : HasFDerivAt (fun y : F ↦ η (Y y)) (η.comp (fderiv ℝ (fun y ↦ (Y y : F)) x)) x :=
      η.hasFDerivAt.comp x hY'
    have := hη.clm_apply hZ'
    change fderiv ℝ (fun y : F ↦ η (Y y) (Z y)) x v = _
    rw [this.fderiv]
    exact η_deriv _ _ _ _ _
  timeOrientation := e₀T
  timeOrientation_contMDiff := by
    intro x
    rw [contMDiffAt_section_iff]
    simp only [e₀T, trivializationAt_model_space_apply]
    exact contMDiffAt_const
  timeOrientation_timelike _ := by
    change η e₀ e₀ < 0
    rw [η_e₀_e₀]
    norm_num

lemma minkowski_g (x : F) (v w : TangentSpace 𝓘(ℝ, F) x) : minkowski.g x v w = η v w := rfl

/-- Minkowski space satisfies the null convergence condition: its Ricci curvature vanishes. -/
theorem minkowski_nullConvergence : minkowski.NullConvergence := by
  intro x k _
  have h : minkowski.ricci x k k = Manifold.ricci 𝓘(ℝ, F) x k k := rfl
  rw [h, Manifold.ricci_vectorSpace]

/-- `∂₀ + ∂₁` is a future-directed null vector of Minkowski space, at every point. -/
theorem minkowski_isFutureNull (x : F) :
    minkowski.IsFutureNull x (e₀ + e₁ : F) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (e₀ + e₁ : F) ≠ 0
    intro h
    have := congrArg (η e₀) h
    rw [map_add, η_e₀_e₀, η_e₀_e₁, map_zero] at this
    norm_num at this
  · change η (e₀ + e₁) (e₀ + e₁) = 0
    simp only [map_add, add_apply, η_e₀_e₀, η_e₁_e₁, η_e₀_e₁, η_symm e₁ e₀]
    norm_num
  · change η (e₀ + e₁) e₀ < 0
    rw [η_symm, map_add, η_e₀_e₀, η_e₀_e₁]
    norm_num

/-- The velocity curve `t ↦ (p + t v, v)` of the straight line through `p` with velocity `v`. -/
def line (p v : F) : ℝ → TangentBundle 𝓘(ℝ, F) F := fun t ↦ ⟨p + t • v, v⟩

lemma hasDerivAt_line (p v : F) (t : ℝ) : HasDerivAt (fun r : ℝ ↦ p + r • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add p

-- On a singleton neither within-derivative condition constrains even an arbitrary `u`.
private example (u : ℝ → TangentBundle 𝓘(ℝ, F) F) (t : ℝ) :
    minkowski.IsGeodesicVelocityCurveOn u {t} := by
  have hi : ¬ AccPt t (𝓟 ({t} : Set ℝ)) := by
    rw [accPt_iff_clusterPt, inf_principal]
    simp [ClusterPt]
  constructor
  · rintro s (hs : s = t)
    subst s
    exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_not_accPt hi)
  · rintro s (hs : s = t) W _
    subst s
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_not_accPt hi)

/-- Straight lines satisfy the weak geodesic velocity conditions on every parameter set. -/
theorem isGeodesicVelocityCurveOn_line (p v : F) (s : Set ℝ) :
    minkowski.IsGeodesicVelocityCurveOn (line p v) s where
  hasMFDerivWithinAt_proj t _ := by
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun r : ℝ ↦ p + r • v) t
        (ContinuousLinearMap.toSpanSingleton ℝ v) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_line p v t).hasFDerivAt
    exact h.hasMFDerivWithinAt
  hasDerivWithinAt_g t _ W hW := by
    change HasDerivWithinAt (fun r : ℝ ↦ η v (W (p + r • v)))
      (η v (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F W (p + t • v) v)) s t
    have hcov := CovariantDerivative.leviCivitaConnection_vectorSpace_apply hW v
    have hW' := (differentiableAt_of_mdiffAt hW).hasFDerivAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ (W (p + r • v) : F))
        (fderiv ℝ (fun y ↦ (W y : F)) (p + t • v) v) t :=
      hW'.comp_hasDerivAt t (hasDerivAt_line p v t)
    refine ((η v).hasFDerivAt.comp_hasDerivAt t hcomp).hasDerivWithinAt.congr_deriv ?_
    exact congrArg (fun z : F ↦ η v z) hcov.symm

/-- **Minkowski space is future null geodesically complete.** For each future null initial
velocity, the corresponding straight line is a geodesic on all future affine parameters. -/
theorem not_minkowski_isFutureNullGeodesicallyIncomplete :
    ¬ minkowski.IsFutureNullGeodesicallyIncomplete := by
  rintro ⟨p, v, -, h⟩
  have h0 : line p v 0 = ⟨p, v⟩ := by
    change (⟨p + (0 : ℝ) • id (α := F) v, v⟩ : TangentBundle 𝓘(ℝ, F) F) = ⟨p, v⟩
    rw [zero_smul, add_zero]
  exact h ⟨line p v, h0, isGeodesicVelocityCurveOn_line p v _⟩

/-- The straight timelike line `t ↦ p + t ∂₀` is a future-directed timelike curve. -/
theorem isFutureTimelikeCurve_timeLine (p : F) :
    minkowski.IsFutureTimelikeCurve (fun t : ℝ ↦ p + t • e₀) := by
  refine ⟨by fun_prop, ∅, fun _ _ ↦ by simp, fun a b hab _ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffOn
  · have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun r : ℝ ↦ p + r • e₀) t
        (ContinuousLinearMap.toSpanSingleton ℝ e₀) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_line p e₀ t).hasFDerivAt
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t :=
      (uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt
    rw [hd.hasMFDerivWithinAt.mfderivWithin hu]
    change minkowski.IsFutureTimelike (p + t • e₀) ((1 : ℝ) • e₀)
    rw [one_smul]
    change η e₀ e₀ < 0 ∧ η e₀ e₀ < 0
    rw [η_e₀_e₀]
    norm_num

/-- The straight timelike line `t ↦ p + t ∂₀` is inextendible. -/
theorem isInextendibleCurve_timeLine (p : F) :
    IsInextendibleCurve (fun t : ℝ ↦ p + t • e₀) := by
  have key : ∀ t : ℝ, (p + t • e₀) 0 = p 0 + t := by
    intro t; simp [e₀]
  have h0 : Continuous fun q : F ↦ q 0 := (EuclideanSpace.proj (0 : Fin 4)).continuous
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have := (h0.tendsto q).comp hq
    simp only [Function.comp_def, key] at this
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_add_const_left _ _ tendsto_id) _ this
  · have := (h0.tendsto q).comp hq
    simp only [Function.comp_def, key] at this
    exact not_tendsto_nhds_of_tendsto_atBot
      (tendsto_atBot_add_const_left _ _ tendsto_id) _ this

/-- The empty set is not a Cauchy hypersurface of Minkowski space. -/
theorem not_minkowski_isCauchyHypersurface_empty : ¬ minkowski.IsCauchyHypersurface ∅ := by
  intro h
  obtain ⟨t, ht, -⟩ := h _ (isFutureTimelikeCurve_timeLine 0) (isInextendibleCurve_timeLine 0)
  exact ht

end MathlibExtTest.Geometry.Manifold.Lorentzian.Minkowski
