/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.Manifold.Lorentzian.Minkowski
public import MathlibExt.Geometry.Manifold.Lorentzian.TrappedSurface
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The round sphere in Minkowski space is not trapped

Sign and non-vacuity test for `Lorentzian.Spacetime.IsClosedTrappedSurface`: the unit sphere
`{t = 0, |x| = 1}` in four-dimensional Minkowski space is not a closed trapped surface. Its
outgoing future null normal `∂₀ + x` extends to the vector field `K(t, x) = ∂₀ + x`, normal to the
sphere, whose expansion is `θ = 2 > 0` for every orthonormal pair.
-/

@[expose] public section

open Bundle Set Filter Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MathlibExtTest.Geometry.Manifold.Lorentzian.MinkowskiSphere

open _root_.Lorentzian ContinuousLinearMap
open MathlibExtTest.Geometry.Manifold.Lorentzian.Minkowski

/-- Euclidean `ℝ³`, the space slice of Minkowski space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

instance : Fact (finrank ℝ R3 = 2 + 1) := ⟨by simp⟩

/-- The unit sphere of `ℝ³`, a compact smooth surface. -/
abbrev S2 : Type := Metric.sphere (0 : R3) 1

/-- The inclusion `ℝ³ → ℝ⁴` as the time-zero slice of the time–space splitting. -/
def j : R3 →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (splitTimeSpace.symm.toLinearMap.comp (.inr ℝ ℝ R3))

private lemma split_j (x : R3) : splitTimeSpace (j x) = (0, x) :=
  splitTimeSpace.apply_symm_apply (0, x)

lemma j_apply_zero (x : R3) : j x 0 = 0 :=
  congrArg Prod.fst (split_j x)

lemma η_j (a b : R3) : η (j a) (j b) = ⟪a, b⟫ := by
  change MathlibExt.Hyperbolic.lorentzForm (splitTimeSpace (j a)) (splitTimeSpace (j b)) = _
  simp only [split_j, MathlibExt.Hyperbolic.lorentzForm_apply, zero_mul, sub_zero]

lemma η_e₀_j (a : R3) : η e₀ (j a) = 0 := by
  rw [η_e₀_left, j_apply_zero]
  simp

/-- The projection `ℝ⁴ → ℝ⁴` killing the time coordinate, `v ↦ v - v₀ ∂₀`. -/
def P : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - (EuclideanSpace.proj (0 : Fin 4)).smulRight e₀

lemma P_j (a : R3) : P (j a) = j a := by
  simp [P, j_apply_zero]

/-- The sphere `{t = 0, |x| = 1}` in Minkowski space. -/
def ι : S2 → F := fun y ↦ j (y : R3)

lemma hasMFDerivAt_ι (y : S2) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, F) ι y (j ∘L mfderiv (𝓡 2) 𝓘(ℝ, R3) ((↑) : S2 → R3) y) := by
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, R3) ((↑) : S2 → R3) y
      (mfderiv (𝓡 2) 𝓘(ℝ, R3) ((↑) : S2 → R3) y) :=
    ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero y).hasMFDerivAt
  exact j.hasMFDerivAt.comp y h1

lemma mfderiv_ι_apply (y : S2) (w : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡 2) 𝓘(ℝ, F) ι y w = j (mfderiv (𝓡 2) 𝓘(ℝ, R3) ((↑) : S2 → R3) y w) := by
  rw [(hasMFDerivAt_ι y).mfderiv]
  rfl

/-- The round sphere in the time-zero slice is a spacelike immersion: its tangent metric is
positive definite because `j` pulls the Minkowski form back to the Euclidean inner product. -/
theorem isSpacelikeImmersion_sphere : minkowski.IsSpacelikeImmersion (𝓡 2) ι := by
  have hcoe (y : S2) : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, R3) ((↑) : S2 → R3) y) := by
    convert! injective_mvfderiv_subtypeVal_sphere y
  have hj : Function.Injective j := splitTimeSpace.symm.injective.comp LinearMap.inr_injective
  refine ⟨j.contMDiff.comp contMDiff_coe_sphere, ?_, ?_⟩
  · intro y v w hvw
    rw [mfderiv_ι_apply, mfderiv_ι_apply] at hvw
    exact hcoe y (hj hvw)
  · intro y w hw
    let z : R3 := mfderiv (𝓡 2) 𝓘(ℝ, R3) ((↑) : S2 → R3) y w
    rw [minkowski_g, mfderiv_ι_apply]
    change 0 < η (j z) (j z)
    rw [η_j, real_inner_self_pos]
    exact fun h ↦ hw (hcoe y (h.trans (map_zero _).symm))

lemma inner_mfderiv_coe (y : S2) (w : TangentSpace (𝓡 2) y) :
    ⟪(y : R3), mfderiv (𝓡 2) 𝓘(ℝ, R3) ((↑) : S2 → R3) y w⟫ = 0 := by
  have hr := range_mvfderiv_subtypeVal (n := 2) y
  have h : mvfderiv (𝓡 2) ((↑) : S2 → R3) y w ∈ (ℝ ∙ (y : R3))ᗮ := by
    rw [← hr]
    exact LinearMap.mem_range_self _ w
  convert! (Submodule.mem_orthogonal_singleton_iff_inner_right).mp h

/-- The normal vector field `K(v) = ∂₀ + P v` of the sphere. -/
def K : Π x : F, TangentSpace 𝓘(ℝ, F) x := fun x ↦ e₀ + P x

lemma normal_aux (a b : R3) (hab : ⟪a, b⟫ = 0) : η (e₀ + P (j a)) (j b) = 0 := by
  rw [P_j, map_add, add_apply, η_e₀_j, η_j, hab, add_zero]

lemma isNormalAt_K (y : S2) : minkowski.IsNormalAt (𝓡 2) ι y (K (ι y)) := by
  intro w
  change η (e₀ + P (j (y : R3))) (mfderiv (𝓡 2) 𝓘(ℝ, F) ι y w) = 0
  rw [mfderiv_ι_apply]
  exact normal_aux _ _ (inner_mfderiv_coe y w)

lemma η_K_K (y : S2) : η (K (ι y)) (K (ι y)) = 0 := by
  change η (e₀ + P (j (y : R3))) (e₀ + P (j (y : R3))) = 0
  have hy : ⟪(y : R3), (y : R3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  rw [P_j, map_add, map_add, add_apply, add_apply, η_e₀_e₀, η_e₀_j, η_symm (j _) e₀, η_e₀_j, η_j,
    hy]
  norm_num

lemma isFutureNull_K (y : S2) : minkowski.IsFutureNull (ι y) (K (ι y)) := by
  refine ⟨⟨?_, η_K_K y⟩, ?_⟩
  · change (e₀ + P (j (y : R3)) : F) ≠ 0
    intro h
    have := congrArg (η e₀) h
    rw [P_j, map_add, η_e₀_e₀, η_e₀_j, map_zero] at this
    norm_num at this
  · change η (e₀ + P (j (y : R3))) e₀ < 0
    rw [η_symm, P_j, map_add, η_e₀_e₀, η_e₀_j]
    norm_num

lemma mdiffAt_K (x : F) :
    MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (K y)) x := by
  have hd : DifferentiableAt ℝ (fun v : F ↦ e₀ + P v) x := by fun_prop
  have hx : x ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).baseSet := by simp
  rw [(trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).mdifferentiableAt_section_iff 𝓘(ℝ, F) K hx]
  simp only [trivializationAt_model_space_apply]
  exact mdifferentiableAt_iff_differentiableAt.mpr hd

lemma isNormalExtension_K (y : S2) :
    minkowski.IsNormalExtension (𝓡 2) ι y (K (ι y)) K :=
  ⟨rfl, mdiffAt_K _, Eventually.of_forall fun y' ↦ isNormalAt_K y'⟩

lemma connection_K (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    minkowski.connection K x v = P v := by
  change CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F K x v = P v
  rw [CovariantDerivative.leviCivitaConnection_vectorSpace_apply (mdiffAt_K x)]
  have : HasFDerivAt (fun v : F ↦ e₀ + P v) P x := P.hasFDerivAt.const_add e₀
  exact congrArg (fun L : F →L[ℝ] F ↦ L v) this.fderiv

/-- The expansion of `K` along the sphere is `2`, for every orthonormal pair. -/
lemma expansionOnPair_K (y : S2) (e₁ e₂ : TangentSpace (𝓡 2) y)
    (he : minkowski.IsInducedOrthonormalPair (𝓡 2) ι y e₁ e₂) :
    minkowski.expansionOnPair (𝓡 2) ι y K e₁ e₂ = 2 := by
  obtain ⟨h₁, h₂, -⟩ := he
  unfold Spacetime.expansionOnPair
  rw [connection_K, connection_K]
  have hP : ∀ w : TangentSpace (𝓡 2) y,
      P (mfderiv (𝓡 2) 𝓘(ℝ, F) ι y w) = mfderiv (𝓡 2) 𝓘(ℝ, F) ι y w := by
    intro w
    rw [mfderiv_ι_apply]
    exact P_j _
  rw [hP, hP, h₁, h₂]
  norm_num

/-- **The round sphere `{t = 0, |x| = 1}` of Minkowski space is not a closed trapped surface.**
Its outgoing future null normal `∂₀ + x` has expansion `2 > 0`. -/
theorem not_isClosedTrappedSurface_sphere : ¬ minkowski.IsClosedTrappedSurface (𝓡 2) ι := by
  rintro ⟨-, -, -, -, -, -, htr⟩
  let y : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨-, -, hall⟩ := htr y
  obtain ⟨-, ⟨e₁, e₂, he⟩, hneg⟩ := hall (K (ι y)) (isFutureNull_K y) (isNormalAt_K y)
  have := hneg K (isNormalExtension_K y) e₁ e₂ he
  rw [expansionOnPair_K y e₁ e₂ he] at this
  norm_num at this

/-- A curve is not a closed trapped surface: the domain of a closed trapped surface is
two-dimensional. -/
theorem not_isClosedTrappedSurface_curve (γ : ℝ → F) :
    ¬ minkowski.IsClosedTrappedSurface 𝓘(ℝ, ℝ) γ := by
  rintro ⟨h, -⟩
  simp at h

/-- A map from a non-compact surface is not a closed trapped surface. -/
theorem not_isClosedTrappedSurface_plane (ι' : EuclideanSpace ℝ (Fin 2) → F) :
    ¬ minkowski.IsClosedTrappedSurface (𝓡 2) ι' := by
  rintro ⟨-, -, h, -⟩
  exact absurd h (not_compactSpace_iff.mpr inferInstance)

end MathlibExtTest.Geometry.Manifold.Lorentzian.MinkowskiSphere
