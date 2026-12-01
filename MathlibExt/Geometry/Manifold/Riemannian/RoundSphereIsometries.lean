/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.ConformalGroup
public import MathlibExt.Geometry.Manifold.Riemannian.RoundSphere

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The orthogonal group acts on the round sphere by isometries

Let `E` be an `(n + 1)`-dimensional real inner product space. Every linear isometry
`A : E ≃ₗᵢ[ℝ] E` restricts to a diffeomorphism `A.sphereDiffeomorph n` of the unit sphere of `E`
that preserves the round metric `roundSphereMetric`. The round sphere is homogeneous, and more
generally the orthogonal group acts transitively on orthonormal frames.

* `LinearIsometryEquiv.sphereDiffeomorph n A`: the restriction of `A` to the unit sphere, as a
  smooth diffeomorphism, with `coe_sphereDiffeomorph_apply`. Its differential, followed by the
  differential of the inclusion `ι` of the sphere in `E`, is `A` applied to the differential of `ι`
  (`LinearIsometryEquiv.mvfderiv_coe_sphereDiffeomorph`).
* `LinearIsometryEquiv.isIsometryDiffeomorph_sphereDiffeomorph` and
  `LinearIsometryEquiv.sphereDiffeomorph_mem_isometryGroup`: this diffeomorphism is an isometry
  of the round metric, i.e. an element of `Manifold.isometryGroup roundSphereMetric`.
* `LinearIsometryEquiv.sphereDiffeomorphHom n` and `LinearIsometryEquiv.sphereIsometryHom n`: the
  restriction is a group homomorphism into the self-diffeomorphisms of the sphere, and into its
  isometry group (`LinearIsometryEquiv.sphereDiffeomorph_one`,
  `LinearIsometryEquiv.sphereDiffeomorph_mul`); this is the action of the orthogonal group.
* `exists_sphereDiffeomorph_frame`: for points `p` and `q` of the sphere and orthonormal frames
  `b` of the tangent space at `p` and `b'` of the tangent space at `q`, for the round metric, some
  linear isometry `A` of `E` satisfies `A p = q` and sends `b` to `b'` by the differential of
  `A.sphereDiffeomorph n`.
* `exists_sphereDiffeomorph_apply_eq` and `exists_mem_isometryGroup_roundSphereMetric_apply_eq`:
  any two points of the sphere are exchanged by the restriction of a linear isometry, so the
  isometry group of the round sphere acts transitively on it.

For the frame statement, the point `p` together with the images under `dι_p` of the vectors of an
orthonormal frame at `p` form an orthonormal basis of `E`, since the range of `dι_p` is the
orthogonal complement of `p` (Mathlib's `range_mvfderiv_subtypeVal`); `A` is the linear isometry
sending one such basis to the other (`OrthonormalBasis.equiv`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Proposition 3.2 (for the round metric on the unit sphere).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Module

open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

namespace LinearIsometryEquiv

variable (n) in
/-- The smooth diffeomorphism `p ↦ A p` of the unit sphere of `E`, where `finrank ℝ E = n + 1`,
induced by a linear isometry `A` of `E`. -/
def sphereDiffeomorph (A : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1 where
  toFun p := ⟨A p, by simp⟩
  invFun p := ⟨A.symm p, by simp⟩
  left_inv p := by ext; simp
  right_inv p := by ext; simp
  contMDiff_toFun :=
    (A.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      fun p ↦ by simp
  contMDiff_invFun :=
    (A.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      fun p ↦ by simp

@[simp]
theorem coe_sphereDiffeomorph_apply (A : E ≃ₗᵢ[ℝ] E) (p : sphere (0 : E) 1) :
    ((A.sphereDiffeomorph n p : sphere (0 : E) 1) : E) = A p :=
  rfl

/-- The differential of the restriction of a linear isometry `A` to the unit sphere, followed by
the differential of the inclusion `ι` of the sphere, is `A` applied to the differential of `ι`. -/
theorem mvfderiv_coe_sphereDiffeomorph (A : E ≃ₗᵢ[ℝ] E) (p : sphere (0 : E) 1)
    (ξ : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (A.sphereDiffeomorph n p)
        (mfderiv (𝓡 n) (𝓡 n) (A.sphereDiffeomorph n) p ξ) =
      A (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p ξ) := by
  have hι (q : sphere (0 : E) 1) :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) q :=
    (contMDiff_coe_sphere (m := 1) q).mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) (A.sphereDiffeomorph n) p :=
    (A.sphereDiffeomorph n).mdifferentiable (by simp) p
  have hA : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) A (p : E) :=
    A.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt (n := 1) one_ne_zero
  have hcomp : ((↑) : sphere (0 : E) 1 → E) ∘ A.sphereDiffeomorph n =
      A ∘ ((↑) : sphere (0 : E) 1 → E) := rfl
  have h1 := mvfderiv_comp_apply p (hι (A.sphereDiffeomorph n p)) hφ ξ
  have h2 := mvfderiv_comp_apply p hA (hι p) ξ
  rw [hcomp] at h1
  have hf : fderiv ℝ (⇑A) (p : E) = (A.toContinuousLinearEquiv : E →L[ℝ] E) :=
    A.toContinuousLinearEquiv.fderiv
  rw [← h1, h2, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hf]
  rfl

/-- The restriction of a linear isometry to the unit sphere is an isometry of the round
metric. -/
theorem isIsometryDiffeomorph_sphereDiffeomorph (A : E ≃ₗᵢ[ℝ] E) :
    Manifold.IsIsometryDiffeomorph (roundSphereMetric (E := E) (n := n)) roundSphereMetric
      (A.sphereDiffeomorph n) := by
  intro p ξ η
  simp only [roundSphereMetric_inner_apply, mvfderiv_coe_sphereDiffeomorph,
    LinearIsometryEquiv.inner_map_map]

/-- The restriction of a linear isometry to the unit sphere lies in the isometry group of the
round metric. -/
theorem sphereDiffeomorph_mem_isometryGroup (A : E ≃ₗᵢ[ℝ] E) :
    A.sphereDiffeomorph n ∈ Manifold.isometryGroup (roundSphereMetric (E := E) (n := n)) :=
  (Manifold.mem_isometryGroup _ _).2 A.isIsometryDiffeomorph_sphereDiffeomorph

variable (n) in
/-- The restriction to the unit sphere of `E`, where `finrank ℝ E = n + 1`, as a group
homomorphism from the linear isometries of `E` to the self-diffeomorphisms of the sphere:
`(A * B).sphereDiffeomorph n = A.sphereDiffeomorph n * B.sphereDiffeomorph n`, with `A * B` the
composite `p ↦ A (B p)`. -/
def sphereDiffeomorphHom : (E ≃ₗᵢ[ℝ] E) →* (sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1) where
  toFun A := A.sphereDiffeomorph n
  map_one' := Diffeomorph.ext fun _ ↦ rfl
  map_mul' _ _ := Diffeomorph.ext fun _ ↦ rfl

@[simp]
theorem sphereDiffeomorphHom_apply (A : E ≃ₗᵢ[ℝ] E) :
    sphereDiffeomorphHom n A = A.sphereDiffeomorph n :=
  rfl

/-- The restriction of the identity to the unit sphere is the identity. -/
@[simp]
theorem sphereDiffeomorph_one : (1 : E ≃ₗᵢ[ℝ] E).sphereDiffeomorph n = 1 :=
  (sphereDiffeomorphHom n).map_one

/-- The restriction of the composite `A * B` (first `B`, then `A`) to the unit sphere is the
composite of the restrictions, in the same order. -/
@[simp]
theorem sphereDiffeomorph_mul (A B : E ≃ₗᵢ[ℝ] E) :
    (A * B).sphereDiffeomorph n = A.sphereDiffeomorph n * B.sphereDiffeomorph n :=
  (sphereDiffeomorphHom n).map_mul A B

variable (n) in
/-- The action of the orthogonal group of `E` on the round sphere by isometries, where
`finrank ℝ E = n + 1`: restriction to the unit sphere, as a group homomorphism from the linear
isometries of `E` to the isometry group of the round metric. -/
def sphereIsometryHom :
    (E ≃ₗᵢ[ℝ] E) →* Manifold.isometryGroup (roundSphereMetric (E := E) (n := n)) :=
  (sphereDiffeomorphHom n).codRestrict _ sphereDiffeomorph_mem_isometryGroup

@[simp]
theorem coe_sphereIsometryHom_apply (A : E ≃ₗᵢ[ℝ] E) :
    (sphereIsometryHom n A : sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1) =
      A.sphereDiffeomorph n :=
  rfl

end LinearIsometryEquiv

/-! ### Transitivity on points and on orthonormal frames -/

/-- The orthonormal basis of `E` made of a point `p` of the unit sphere followed by the images
under `dι_p` of an orthonormal frame at `p`. -/
private def sphereFrameBasis (p : sphere (0 : E) 1) (b : Fin n → TangentSpace (𝓡 n) p)
    (hb : ∀ i j, (roundSphereMetric (E := E) (n := n)).inner p (b i) (b j) =
      if i = j then 1 else 0) :
    OrthonormalBasis (Fin (n + 1)) ℝ E := by
  classical
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let v : Fin (n + 1) → E :=
    Fin.cons (p : E) fun i ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p (b i)
  have hperp (i : Fin n) : ⟪(p : E), mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p (b i)⟫ = 0 := by
    have hmem : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p (b i) ∈ (ℝ ∙ (p : E))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n) p]
      exact LinearMap.mem_range_self _ _
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) hmem
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [v]
    · simp [v, hperp, (Fin.succ_ne_zero j).symm]
    · simp [v, real_inner_comm, hperp, Fin.succ_ne_zero i]
    · simpa [v, Fin.succ_inj] using hb i j
  exact OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using
      (Fact.out : finrank ℝ E = n + 1).symm)).ge

private theorem sphereFrameBasis_zero (p : sphere (0 : E) 1) (b : Fin n → TangentSpace (𝓡 n) p)
    (hb : ∀ i j, (roundSphereMetric (E := E) (n := n)).inner p (b i) (b j) =
      if i = j then 1 else 0) :
    sphereFrameBasis p b hb 0 = p := by
  simp [sphereFrameBasis]

private theorem sphereFrameBasis_succ (p : sphere (0 : E) 1) (b : Fin n → TangentSpace (𝓡 n) p)
    (hb : ∀ i j, (roundSphereMetric (E := E) (n := n)).inner p (b i) (b j) =
      if i = j then 1 else 0)
    (i : Fin n) :
    sphereFrameBasis p b hb i.succ = mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p (b i) := by
  simp [sphereFrameBasis]

/-- **The orthogonal group acts transitively on orthonormal frames of the round sphere.** For
points `p` and `q` of the unit sphere of an `(n + 1)`-dimensional real inner product space `E`, and
orthonormal frames `b` at `p` and `b'` at `q` for the round metric, there is a linear isometry `A`
of `E` with `A p = q` whose restriction to the sphere sends `b` to `b'` by its differential. -/
theorem exists_sphereDiffeomorph_frame (p q : sphere (0 : E) 1)
    (b : Fin n → TangentSpace (𝓡 n) p) (b' : Fin n → TangentSpace (𝓡 n) q)
    (hb : ∀ i j, (roundSphereMetric (E := E) (n := n)).inner p (b i) (b j) =
      if i = j then 1 else 0)
    (hb' : ∀ i j, (roundSphereMetric (E := E) (n := n)).inner q (b' i) (b' j) =
      if i = j then 1 else 0) :
    ∃ A : E ≃ₗᵢ[ℝ] E, A.sphereDiffeomorph n p = q ∧
      ∀ i, mfderiv (𝓡 n) (𝓡 n) (A.sphereDiffeomorph n) p (b i) = b' i := by
  let A := (sphereFrameBasis p b hb).equiv (sphereFrameBasis q b' hb') (Equiv.refl _)
  have hAp : A p = q := by
    rw [← sphereFrameBasis_zero p b hb, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply,
      sphereFrameBasis_zero]
  have hpq : A.sphereDiffeomorph n p = q :=
    Subtype.ext (by rw [LinearIsometryEquiv.coe_sphereDiffeomorph_apply]; exact hAp)
  refine ⟨A, hpq, fun i ↦ ?_⟩
  apply injective_mvfderiv_subtypeVal_sphere (n := n) (A.sphereDiffeomorph n p)
  rw [A.mvfderiv_coe_sphereDiffeomorph p (b i), ← sphereFrameBasis_succ p b hb,
    OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, sphereFrameBasis_succ, hpq]

/-- Any two points of the unit sphere are exchanged by the restriction of a linear isometry. -/
theorem exists_sphereDiffeomorph_apply_eq (p q : sphere (0 : E) 1) :
    ∃ A : E ≃ₗᵢ[ℝ] E, A.sphereDiffeomorph n p = q ∧ A.sphereDiffeomorph n q = p := by
  have h : (ℝ ∙ ((p : E) - q))ᗮ.reflection p = q := Submodule.reflection_sub (by simp)
  refine ⟨(ℝ ∙ ((p : E) - q))ᗮ.reflection, Subtype.ext ?_, Subtype.ext ?_⟩
  · simpa using h
  · rw [LinearIsometryEquiv.coe_sphereDiffeomorph_apply]
    exact (congrArg (ℝ ∙ ((p : E) - q))ᗮ.reflection h).symm.trans
      (Submodule.reflection_reflection _ _)

/-- **The round sphere is homogeneous**: its isometry group acts transitively on it. -/
theorem exists_mem_isometryGroup_roundSphereMetric_apply_eq (p q : sphere (0 : E) 1) :
    ∃ φ ∈ Manifold.isometryGroup (roundSphereMetric (E := E) (n := n)), φ p = q := by
  obtain ⟨A, hA, -⟩ := exists_sphereDiffeomorph_apply_eq (n := n) p q
  exact ⟨A.sphereDiffeomorph n, A.sphereDiffeomorph_mem_isometryGroup, hA⟩
