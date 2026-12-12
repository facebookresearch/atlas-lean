/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparison

/-!
# Tests for the comparison of simplicial and singular homology

A point and two points of the real line, labelled `0` and `1`. The comparison theorems compute
the rational singular homology of the point (`H₀ = ℚ`, `H̃₀ = 0`) and the relative homology of the
pair (two points, one point) in degree `0` (`ℚ`) from the reduced Betti numbers of their label
schemes. The boundary of the triangle with vertices the standard basis vectors of `ℝ³` has
`H₁ = ℚ`: the reduced Betti number of its labelled faces in index `2` is `1`, read off from the
acyclicity of the full simplex.
-/

-- These fixtures and checks are private to the test module.
set_option linter.privateModule false

open Finset MathlibExt.Combinatorics.RationalSimplicialHomologyShared
  MathlibExt.AlgebraicTopology.SimplicialComplex _root_.AlgebraicTopology

namespace MathlibExtTest.AlgebraicTopology.SimplicialComplex.SingularComparison

/-- The point `0` of the real line, as a geometric simplicial complex. -/
private def point : Geometry.SimplicialComplex ℝ ℝ where
  faces := {{0}}
  isRelLowerSet_faces := by
    rintro a rfl
    refine ⟨singleton_nonempty _, fun b hb hne => ?_⟩
    rcases subset_singleton_iff.1 hb with rfl | rfl
    · exact absurd hne (by simp)
    · rfl
  indep := by
    rintro s rfl
    exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro s t rfl rfl
    simp

/-- The two points `0` and `1` of the real line. -/
private def twoPoints : Geometry.SimplicialComplex ℝ ℝ where
  faces := {{0}, {1}}
  isRelLowerSet_faces := by
    rintro a (rfl | rfl) <;>
    · refine ⟨singleton_nonempty _, fun b hb hne => ?_⟩
      rcases subset_singleton_iff.1 hb with rfl | rfl
      · exact absurd hne (by simp)
      · simp
  indep := by
    rintro s (rfl | rfl) <;> exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro s t (rfl | rfl) (rfl | rfl) <;> simp

private lemma point_faces_finite : point.faces.Finite := Set.finite_singleton _

private lemma twoPoints_faces_finite : twoPoints.faces.Finite :=
  (Set.finite_singleton _).insert _

private lemma point_faces_subset : point.faces ⊆ twoPoints.faces := by
  rintro s rfl
  exact Or.inl rfl

/-- The labelling sending `0` to `0` and every other point to `1`. -/
private noncomputable def label (x : ℝ) : ℕ := if x = 0 then 0 else 1

private lemma vertices_twoPoints : twoPoints.vertices = {0, 1} := by
  ext x
  simp [Geometry.SimplicialComplex.mem_vertices, twoPoints]

private lemma vertices_point : point.vertices = {0} := by
  ext x
  simp [Geometry.SimplicialComplex.mem_vertices, point]

private lemma injOn_label : Set.InjOn label twoPoints.vertices := by
  rw [vertices_twoPoints]
  rintro x (rfl | rfl) y (rfl | rfl) h <;> simp_all [label]

private lemma injOn_label_point : Set.InjOn label point.vertices := by
  rw [vertices_point]
  exact Set.injOn_singleton _ _

private lemma labelScheme_point :
    insert ∅ (point_faces_finite.toFinset.image (Finset.image label)) = {∅, {0}} := by
  have : point_faces_finite.toFinset = {{0}} := by
    ext s
    simp [point]
  rw [this]
  simp [label]

private lemma labelScheme_twoPoints :
    insert ∅ (twoPoints_faces_finite.toFinset.image (Finset.image label)) = {∅, {0}, {1}} := by
  have : twoPoints_faces_finite.toFinset = {{0}, {1}} := by
    ext s
    simp [twoPoints]
  rw [this]
  simp [label]

-- The comparison map is a quasi-isomorphism.
example : QuasiIso (faceChainMap (hL := twoPoints_faces_finite)
    (fun _ hx => injOn_label.leftInvOn_invFunOn hx)) :=
  quasiIso_faceChainMap twoPoints_faces_finite _

/-- The augmentation of a point has rank one. -/
private lemma rank_boundaryMatrix_point :
    (boundaryMatrix ({∅, {0}} : Finset (Finset ℕ)) 0).rank = 1 :=
  rank_boundaryMatrix_zero_eq_one (by decide) (v := 0) (by decide)

-- A point has vanishing reduced homology in degree `0`.
example : Module.finrank ℚ (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) 0
    (TopCat.of point.space)) = 0 := by
  have h := finrank_reducedSingularHomology point point_faces_finite injOn_label_point 0
  rw [labelScheme_point] at h
  have h2 : facesOfCard ({∅, {0}} : Finset (Finset ℕ)) (0 + 1 + 1) = ∅ := by decide
  have hr1 : (boundaryMatrix ({∅, {0}} : Finset (Finset ℕ)) (0 + 1)).rank = 0 := by
    have : IsEmpty (facesOfCard ({∅, {0}} : Finset (Finset ℕ)) (0 + 1 + 1)) := by
      rw [h2]; infer_instance
    exact le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq Fintype.card_eq_zero))
      (Nat.zero_le _)
  have hc : (facesOfCard ({∅, {0}} : Finset (Finset ℕ)) (0 + 1)).card = 1 := by decide
  rw [reducedBetti, ite_eq_right (by omega), show 0 + 1 - 1 = 0 from rfl,
    rank_boundaryMatrix_point, hr1, hc] at h
  omega

-- The pair (two points, one point) has one-dimensional relative homology in degree `0`.
example : Module.finrank ℚ ((relativeSingularHomologyFunctor (ModuleCat.{0} ℚ)
    (ModuleCat.of ℚ ℚ) 0).obj (spacePair point_faces_subset)) = 1 := by
  have h := finrank_relativeSingularHomology point_faces_subset twoPoints_faces_finite
    injOn_label 0
  rw [labelScheme_twoPoints,
    show twoPoints_faces_finite.subset point_faces_subset = point_faces_finite from rfl,
    labelScheme_point, relativeBetti,
    show ({∅, {0}, {1}} : Finset (Finset ℕ)) \ {∅, {0}} = {{1}} by decide] at h
  have h1 : facesOfCard ({{1}} : Finset (Finset ℕ)) (0 + 1 + 1) = ∅ := by decide
  have h0 : facesOfCard ({{1}} : Finset (Finset ℕ)) (0 + 1 - 1) = ∅ := by decide
  have hr1 : (boundaryMatrix ({{1}} : Finset (Finset ℕ)) (0 + 1)).rank = 0 := by
    have : IsEmpty (facesOfCard ({{1}} : Finset (Finset ℕ)) (0 + 1 + 1)) := by
      rw [h1]; infer_instance
    exact le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq Fintype.card_eq_zero))
      (Nat.zero_le _)
  have hr0 : (boundaryMatrix ({{1}} : Finset (Finset ℕ)) (0 + 1 - 1)).rank = 0 := by
    have : IsEmpty (facesOfCard ({{1}} : Finset (Finset ℕ)) (0 + 1 - 1)) := by
      rw [h0]; infer_instance
    exact le_antisymm ((Matrix.rank_le_card_height _).trans (le_of_eq Fintype.card_eq_zero))
      (Nat.zero_le _)
  have hc : (facesOfCard ({{1}} : Finset (Finset ℕ)) (0 + 1)).card = 1 := by decide
  rw [reducedBetti, ite_eq_right (by omega), hr0, hr1, hc] at h
  omega

-- A point has one-dimensional homology in degree `0`.
example : Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of point.space)) = 1 := by
  have h := finrank_singularHomology point point_faces_finite injOn_label_point 0
  have hS : point_faces_finite.toFinset.image (Finset.image label) = {{0}} := by
    have : point_faces_finite.toFinset = {{0}} := by
      ext s
      simp [point]
    rw [this]
    simp [label]
  rw [hS] at h
  have h1 : facesOfCard ({{0}} : Finset (Finset ℕ)) (0 + 1 + 1) = ∅ := by decide
  have h0 : facesOfCard ({{0}} : Finset (Finset ℕ)) (0 + 1 - 1) = ∅ := by decide
  have hr1 : (boundaryMatrix ({{0}} : Finset (Finset ℕ)) (0 + 1)).rank = 0 := by
    have : IsEmpty (facesOfCard ({{0}} : Finset (Finset ℕ)) (0 + 1 + 1)) := by
      rw [h1]; infer_instance
    exact le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq Fintype.card_eq_zero))
      (Nat.zero_le _)
  have hr0 : (boundaryMatrix ({{0}} : Finset (Finset ℕ)) (0 + 1 - 1)).rank = 0 := by
    have : IsEmpty (facesOfCard ({{0}} : Finset (Finset ℕ)) (0 + 1 - 1)) := by
      rw [h0]; infer_instance
    exact le_antisymm ((Matrix.rank_le_card_height _).trans (le_of_eq Fintype.card_eq_zero))
      (Nat.zero_le _)
  have hc : (facesOfCard ({{0}} : Finset (Finset ℕ)) (0 + 1)).card = 1 := by decide
  rw [reducedBetti, ite_eq_right (by omega), hr0, hr1, hc] at h
  omega

/-! ### The boundary of a triangle -/

/-- Two families with the same members of sizes `k` and `k + 1` have boundary matrices of the same
rank in degree `k`. -/
private lemma rank_boundaryMatrix_congr {T T' : Finset (Finset ℕ)} {k : ℕ}
    (h₀ : facesOfCard T k = facesOfCard T' k) (h₁ : facesOfCard T (k + 1) = facesOfCard T' (k + 1))
        :
    (boundaryMatrix T k).rank = (boundaryMatrix T' k).rank := by
  have : boundaryMatrix T k = (boundaryMatrix T' k).submatrix
      (Equiv.subtypeEquivRight fun _ => by rw [h₀]) (Equiv.subtypeEquivRight fun _ => by rw [h₁])
          := by
    ext τ σ
    simp [boundaryMatrix_apply]
  rw [this, Matrix.rank_submatrix]

/-- The boundary of the triangle on `0, 1, 2`, without the empty face. -/
private def triangle : Finset (Finset ℕ) := {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

private lemma rank_boundaryMatrix_of_isEmpty {T : Finset (Finset ℕ)} {k : ℕ}
    (h : facesOfCard T (k + 1) = ∅) : (boundaryMatrix T k).rank = 0 := by
  have : IsEmpty (facesOfCard T (k + 1)) := by rw [h]; infer_instance
  exact le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq Fintype.card_eq_zero))
    (Nat.zero_le _)

/-- The edge matrix of the triangle has rank `2`, read off from the acyclicity of the full
simplex. -/
private lemma rank_boundaryMatrix_triangle_one : (boundaryMatrix triangle 1).rank = 2 := by
  have hP : ({0, 1, 2} : Finset ℕ).Nonempty := ⟨0, by simp⟩
  have h3 := reducedBetti_powerset hP 3
  have h2 := reducedBetti_powerset hP 2
  have hr3 := rank_boundaryMatrix_of_isEmpty (T := ({0, 1, 2} : Finset ℕ).powerset) (k := 3)
    (by decide)
  have hc3 : (facesOfCard ({0, 1, 2} : Finset ℕ).powerset 3).card = 1 := by decide
  have hc2 : (facesOfCard ({0, 1, 2} : Finset ℕ).powerset 2).card = 3 := by decide
  rw [reducedBetti, ite_eq_right (by omega), show 3 - 1 = 2 from rfl, hr3, hc3] at h3
  rw [reducedBetti, ite_eq_right (by omega), show 2 - 1 = 1 from rfl, hc2] at h2
  rw [rank_boundaryMatrix_congr (T' := ({0, 1, 2} : Finset ℕ).powerset) (by decide) (by decide)]
  omega

/-- The boundary of the triangle has reduced Betti number `1` in index `2`: `dim H₁ = 1`. -/
private lemma reducedBetti_triangle_two : reducedBetti triangle 2 = 1 := by
  have hr2 := rank_boundaryMatrix_of_isEmpty (T := triangle) (k := 2) (by decide)
  have hc : (facesOfCard triangle 2).card = 3 := by decide
  rw [reducedBetti, ite_eq_right (by omega), show 2 - 1 = 1 from rfl,
    rank_boundaryMatrix_triangle_one, hr2, hc]
  norm_num

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vectors of `ℝ³`. -/
private noncomputable def basisVec (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

private lemma linearIndependent_e : LinearIndependent ℝ basisVec := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
  convert this using 1
  funext i
  simp [basisVec]

private lemma basisVec_injective : Function.Injective basisVec := linearIndependent_e.injective

/-- The vertices `basisVec 0, basisVec 1, basisVec 2` of the triangle. -/
private noncomputable def triangleVertices : Finset ℝ³ := univ.map ⟨basisVec, basisVec_injective⟩

private lemma affineIndependent_triangleVertices : AffineIndependent ℝ (Subtype.val : {x // x ∈
    triangleVertices} → ℝ³) := by
  have h : (triangleVertices : Set ℝ³) = Set.range basisVec := by simp [triangleVertices]
  have := linearIndependent_e.affineIndependent.range
  rw [← h] at this
  exact this

private lemma image_basisVec_subset (u : Finset (Fin 3)) : u.map ⟨basisVec, basisVec_injective⟩ ⊆
    triangleVertices :=
  map_subset_map.2 (subset_univ u)

/-- The boundary of the triangle with vertices `basisVec 0, basisVec 1, basisVec 2` in `ℝ³`: the
images of the nonempty proper subsets of `Fin 3`. -/
private noncomputable def triangleBoundary : Geometry.SimplicialComplex ℝ ℝ³ where
  faces := {t | ∃ u : Finset (Fin 3), u.Nonempty ∧ u ≠ univ ∧ u.map ⟨basisVec, basisVec_injective⟩
      = t}
  isRelLowerSet_faces := by
    rintro t ⟨u, hu, hu', rfl⟩
    refine ⟨hu.map, fun t' ht' hne => ?_⟩
    refine ⟨u.filter (fun i => basisVec i ∈ t'), ?_, fun h => hu' ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi, rfl⟩ := mem_map.1 (ht' hx)
      exact ⟨i, mem_filter.2 ⟨hi, hx⟩⟩
    · exact eq_univ_of_forall fun i => (mem_filter.1 (h ▸ mem_univ i)).1
    · ext x
      simp only [mem_map, mem_filter, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_map.1 (ht' hx)
        exact ⟨i, ⟨hi, hx⟩, rfl⟩
  indep := by
    rintro t ⟨u, -, -, rfl⟩
    exact affineIndependent_triangleVertices.mono (by exact_mod_cast image_basisVec_subset u)
  inter_subset_convexHull := by
    rintro t t' ⟨u, -, -, rfl⟩ ⟨u', -, -, rfl⟩
    exact (affineIndependent_triangleVertices.convexHull_inter (image_basisVec_subset u)
        (image_basisVec_subset u')).ge

private lemma triangleBoundary_faces_finite : triangleBoundary.faces.Finite := by
  apply (Set.finite_range fun u : Finset (Fin 3) => u.map ⟨basisVec, basisVec_injective⟩).subset
  rintro t ⟨u, -, -, rfl⟩
  exact ⟨u, rfl⟩

/-- The labelling `basisVec i ↦ i` of the vertices. -/
private noncomputable def triangleLabel (x : ℝ³) : ℕ := if x = basisVec 0 then 0 else if x =
    basisVec 1 then 1 else 2

private lemma triangleLabel_basisVec (i : Fin 3) : triangleLabel (basisVec i) = i := by
  fin_cases i <;> simp [triangleLabel, basisVec_injective.eq_iff]

private lemma vertices_subset_triangleVertices : triangleBoundary.vertices ⊆ triangleVertices := by
  intro x hx
  obtain ⟨u, -, -, hu⟩ := (Geometry.SimplicialComplex.mem_vertices.1 hx : {x} ∈
      triangleBoundary.faces)
  exact image_basisVec_subset u (hu ▸ mem_singleton_self x)

private lemma injOn_triangleLabel : Set.InjOn triangleLabel triangleBoundary.vertices := by
  intro x hx y hy hxy
  obtain ⟨i, -, rfl⟩ := mem_map.1 (vertices_subset_triangleVertices hx)
  obtain ⟨j, -, rfl⟩ := mem_map.1 (vertices_subset_triangleVertices hy)
  simp only [Function.Embedding.coeFn_mk, triangleLabel_basisVec] at hxy
  rw [Fin.val_injective hxy]

private lemma labelFaces_triangleBoundary :
    triangleBoundary_faces_finite.toFinset.image (Finset.image triangleLabel) = triangle := by
  have h1 : triangleBoundary_faces_finite.toFinset =
      (univ.filter fun u : Finset (Fin 3) => u.Nonempty ∧ u ≠ univ).image
        (fun u => u.map ⟨basisVec, basisVec_injective⟩) := by
    ext t
    simp [triangleBoundary, and_assoc]
  have h2 : ∀ u : Finset (Fin 3), (u.map ⟨basisVec, basisVec_injective⟩).image triangleLabel =
      u.image Fin.val := by
    intro u
    ext n
    simp [triangleLabel_basisVec]
  rw [h1, image_image]
  simp only [Function.comp_def, h2]
  decide

-- The labelled faces of the triangle boundary are the six nonempty proper subsets of `{0, 1, 2}`.
example : labelFaces triangleBoundary triangleBoundary_faces_finite triangleLabel = triangle :=
  labelFaces_triangleBoundary

-- Its simplicial chain complex has one-dimensional homology in degree `1`.
example : Module.finrank ℚ ((simplicialChainComplex
    (labelFaces triangleBoundary triangleBoundary_faces_finite triangleLabel)
    (isIntervalClosedFamily_labelFaces fun _ hx =>
      injOn_triangleLabel.leftInvOn_invFunOn hx)).homology 1) = 1 := by
  have h := finrank_homology_simplicialChainComplex
    (isIntervalClosedFamily_labelFaces (hL := triangleBoundary_faces_finite)
      fun _ hx => injOn_triangleLabel.leftInvOn_invFunOn hx)
    (empty_notMem_labelFaces (hL := triangleBoundary_faces_finite)) 1
  have h2 : reducedBetti (labelFaces triangleBoundary triangleBoundary_faces_finite triangleLabel)
      (1 + 1) = 1 := by
    rw [show labelFaces triangleBoundary triangleBoundary_faces_finite triangleLabel = triangle from
      labelFaces_triangleBoundary]
    exact reducedBetti_triangle_two
  rw [h2] at h
  exact_mod_cast h

-- The boundary of a triangle has one-dimensional rational homology in degree `1`.
example : Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of triangleBoundary.space)) = 1 := by
  have h := finrank_singularHomology triangleBoundary triangleBoundary_faces_finite
      injOn_triangleLabel 1
  rw [labelFaces_triangleBoundary, reducedBetti_triangle_two] at h
  exact_mod_cast h

end MathlibExtTest.AlgebraicTopology.SimplicialComplex.SingularComparison
