/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.RoundSphereIsometries

/-!
# Tests for the isometries of the round sphere

These examples check that the antipodal map and reflections of the unit sphere are isometries of
the round metric, that the two points of the `0`-sphere are exchanged by an isometry, that the
isometry group acts transitively on the round `2`-sphere, apply the frame statement to a frame
and its negative at the same point, and check the composition order of the restriction
homomorphism on two noncommuting isometries of the circle.
-/

@[expose] public section

open Metric Module

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.Riemannian.RoundSphereIsometries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

-- The antipodal map of the sphere is an isometry of the round metric.
example : (LinearIsometryEquiv.neg ℝ (E := E)).sphereDiffeomorph n ∈
    Manifold.isometryGroup (roundSphereMetric (E := E) (n := n)) :=
  LinearIsometryEquiv.sphereDiffeomorph_mem_isometryGroup _

example (p : sphere (0 : E) 1) :
    (((LinearIsometryEquiv.neg ℝ (E := E)).sphereDiffeomorph n p : sphere (0 : E) 1) : E) = -p := by
  simp

-- Reflections in hyperplanes restrict to isometries of the round sphere.
example (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    Manifold.IsIsometryDiffeomorph (roundSphereMetric (E := E) (n := n)) roundSphereMetric
      (K.reflection.sphereDiffeomorph n) :=
  K.reflection.isIsometryDiffeomorph_sphereDiffeomorph

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))) = 0 + 1) := ⟨by simp⟩

-- On the `0`-sphere `{±e₀}` of the line, the two points are exchanged by an isometry.
example (p q : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    ∃ A : EuclideanSpace ℝ (Fin (0 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (0 + 1)),
      A.sphereDiffeomorph 0 p = q ∧ A.sphereDiffeomorph 0 q = p :=
  exists_sphereDiffeomorph_apply_eq p q

-- The isometry group of the round `2`-sphere acts transitively on it.
example (p q : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :
    ∃ φ ∈ Manifold.isometryGroup (roundSphereMetric (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2)),
      φ p = q :=
  exists_mem_isometryGroup_roundSphereMetric_apply_eq p q

-- An orthonormal frame at `p` can be sent to its negative by an isometry fixing `p`.
example (p : sphere (0 : E) 1) (b : Fin n → TangentSpace (𝓡 n) p)
    (hb : ∀ i j, (roundSphereMetric (E := E) (n := n)).inner p (b i) (b j) =
      if i = j then 1 else 0) :
    ∃ A : E ≃ₗᵢ[ℝ] E, A.sphereDiffeomorph n p = p ∧
      ∀ i, mfderiv (𝓡 n) (𝓡 n) (A.sphereDiffeomorph n) p (b i) = -b i :=
  exists_sphereDiffeomorph_frame p p b (fun i ↦ -b i) hb (fun i j ↦ by simpa using hb i j)

-- The restriction is a homomorphism: on the circle, with the reflection `flip0` negating the first
-- coordinate and the coordinate swap `swap01`, which do not commute, `flip0 * swap01` (first
-- `swap01`, then `flip0`) sends `e₀` to `e₁`, and `swap01 * flip0` sends it to `-e₁`.

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) := ⟨by simp⟩

/-- The standard basis vector `eᵢ` of the plane. -/
noncomputable abbrev e (i : Fin 2) : EuclideanSpace ℝ (Fin (1 + 1)) := EuclideanSpace.single i 1

/-- The reflection of the plane negating the first coordinate. -/
noncomputable def flip0 : EuclideanSpace ℝ (Fin (1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) :=
  (ℝ ∙ e 0)ᗮ.reflection

/-- The isometry of the plane exchanging the two coordinates. -/
noncomputable def swap01 : EuclideanSpace ℝ (Fin (1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

theorem flip0_e0 : flip0 (e 0) = -e 0 :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg _

theorem flip0_e1 : flip0 (e 1) = e 1 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [e, EuclideanSpace.inner_single_left]

theorem swap01_e0 : swap01 (e 0) = e 1 := by
  simp [swap01, e, LinearIsometryEquiv.piLpCongrLeft_single]

/-- The point `e₀` of the unit circle. -/
noncomputable def p0 : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 := ⟨e 0, by simp [e]⟩

example : ((LinearIsometryEquiv.sphereDiffeomorphHom 1 (flip0 * swap01) p0 :
    sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) : EuclideanSpace ℝ (Fin (1 + 1))) = e 1 := by
  simp [p0, swap01_e0, flip0_e1]

example : ((LinearIsometryEquiv.sphereDiffeomorphHom 1 (swap01 * flip0) p0 :
    sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) : EuclideanSpace ℝ (Fin (1 + 1))) = -e 1 := by
  simp [p0, swap01_e0, flip0_e0]

-- The same homomorphism into the isometry group of the round circle.
example : (LinearIsometryEquiv.sphereIsometryHom 1 (flip0 * swap01) :
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) =
    flip0.sphereDiffeomorph 1 * swap01.sphereDiffeomorph 1 := by
  simp

end MathlibExtTest.Geometry.Manifold.Riemannian.RoundSphereIsometries
