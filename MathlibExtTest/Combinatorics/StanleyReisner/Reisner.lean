/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyReisner.Reisner
public import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparisonChains

/-!
# Tests for Reisner's criterion

Links and boundary matrices of the boundary of a triangle; regular sequences of linear forms on
the face rings of a single vertex, of two points (`ℚ[x, y] ⧸ (x y)`, which is not a domain) and of
the full triangle (three forms; its links are cones, whose reduced Betti numbers vanish); vanishing
of Čech cohomology in degree `0` and a fraction identity in a localization of `ℚ[x, y] ⧸ (x y)`.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.StanleyReisner.Reisner

open MathlibExt.Combinatorics.StanleyReisner
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.CohenMacaulayPartitionabilityAMR156Problem0005Wanted
open MvPolynomial

/-- A single vertex. -/
abbrev vertexComplex : Finset (Finset ℕ) := {∅, {0}}

/-- The boundary of a triangle, a simplicial circle. -/
abbrev triangleBoundary : Finset (Finset ℕ) := {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

theorem isSimplicialComplex_vertexComplex : IsSimplicialComplex vertexComplex := by
  unfold IsSimplicialComplex
  decide

theorem isSimplicialComplex_triangleBoundary : IsSimplicialComplex triangleBoundary := by
  unfold IsSimplicialComplex
  decide

/-- Every facet of the boundary of a triangle is an edge. -/
theorem card_eq_two_of_isFacet_triangleBoundary (F : Finset ℕ)
    (hF : IsFacet triangleBoundary F) : F.card = 2 := by
  have key : ∀ F ∈ triangleBoundary, (∀ G ∈ triangleBoundary, F ⊆ G → G = F) → F.card = 2 := by
    decide
  exact key F hF.1 hF.2

/-- Every facet of a single vertex is the vertex. -/
theorem card_eq_one_of_isFacet_vertexComplex (F : Finset ℕ) (hF : IsFacet vertexComplex F) :
    F.card = 1 := by
  have key : ∀ F ∈ vertexComplex, (∀ G ∈ vertexComplex, F ⊆ G → G = F) → F.card = 1 := by
    decide
  exact key F hF.1 hF.2

-- The links of the boundary of a triangle: the whole circle, and two points.
example : topCard (link triangleBoundary ∅) = 2 := by
  rw [topCard_link isSimplicialComplex_triangleBoundary card_eq_two_of_isFacet_triangleBoundary
    (by decide)]
  rfl

example : topCard (link triangleBoundary {0}) = 1 := by
  rw [topCard_link isSimplicialComplex_triangleBoundary card_eq_two_of_isFacet_triangleBoundary
    (by decide)]
  rfl

example : link triangleBoundary {0} = {∅, {1}, {2}} := by decide

example : IsSimplicialComplex (link triangleBoundary {0}) :=
  isSimplicialComplex_link isSimplicialComplex_triangleBoundary {0}

-- Consecutive boundary matrices of the boundary of a triangle compose to zero.
example : boundaryMatrix triangleBoundary 0 * boundaryMatrix triangleBoundary 1 = 0 :=
  boundaryMatrix_mul_boundaryMatrix_eq_zero
    isSimplicialComplex_triangleBoundary.isIntervalClosedFamily 0

/-- The augmentation of a single vertex has rank `1`. -/
theorem rank_boundaryMatrix_vertexComplex : (boundaryMatrix vertexComplex 0).rank = 1 := by
  apply le_antisymm
  · have := Matrix.rank_le_card_height (boundaryMatrix vertexComplex 0)
    have h1 : (facesOfCard vertexComplex 0).card = 1 := by decide
    simpa [h1] using this
  · rw [Nat.one_le_iff_ne_zero, Ne, Matrix.rank, Submodule.finrank_eq_zero]
    intro h
    have hmem : (boundaryMatrix vertexComplex 0).mulVecLin (fun _ => 1) ∈
        LinearMap.range (boundaryMatrix vertexComplex 0).mulVecLin := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, Matrix.mulVecLin_apply] at hmem
    have := congrFun hmem ⟨∅, by decide⟩
    revert this
    have hs : facesOfCard vertexComplex (0 + 1) = {{0}} := by decide
    simp only [Matrix.mulVec, dotProduct, boundaryMatrix, mul_one, Pi.zero_apply]
    rw [Finset.sum_coe_sort (facesOfCard vertexComplex (0 + 1))
      (fun σ => ∑ v ∈ σ, if σ.erase v = ∅ then (-1 : ℚ) ^ (σ.filter (· < v)).card else 0), hs]
    simp

/-- A single vertex is Cohen–Macaulay over `ℚ`. -/
theorem isCohenMacaulayOverRat_vertexComplex : IsCohenMacaulayOverRat vertexComplex := by
  intro F hF k hk
  have hF' : F = ∅ ∨ F = {0} := by simpa using hF
  rcases hF' with rfl | rfl
  · have hlink : link vertexComplex ∅ = vertexComplex := by decide
    rw [hlink] at hk ⊢
    have htop : topCard vertexComplex = 1 := rfl
    have hk0 : k = 0 := by omega
    subst hk0
    have hcard : (facesOfCard vertexComplex 0).card = 1 := by decide
    simp [reducedBetti, hcard, rank_boundaryMatrix_vertexComplex]
  · have hlink : link vertexComplex {0} = {∅} := by decide
    rw [hlink] at hk
    exact absurd hk (by simp [topCard])

-- The face ring `ℚ[x]` of a single vertex has a regular linear form.
example : ∃ ℓ : List (MvPolynomial (vertexSet vertexComplex) ℚ),
    ℓ.length = 1 ∧ IsLinearRegularSequence ℚ vertexComplex ℓ :=
  exists_isLinearRegularSequence_of_isCohenMacaulayOverRat isSimplicialComplex_vertexComplex
    isCohenMacaulayOverRat_vertexComplex card_eq_one_of_isFacet_vertexComplex

/-! ### Two vertices: the face ring `ℚ[x, y] ⧸ (x y)` -/

/-- Two vertices with no edge. -/
abbrev twoPoints : Finset (Finset ℕ) := {∅, {0}, {1}}

theorem isSimplicialComplex_twoPoints : IsSimplicialComplex twoPoints := by
  unfold IsSimplicialComplex
  decide

/-- Every facet of two points is a point. -/
theorem card_eq_one_of_isFacet_twoPoints (F : Finset ℕ) (hF : IsFacet twoPoints F) :
    F.card = 1 := by
  have key : ∀ F ∈ twoPoints, (∀ G ∈ twoPoints, F ⊆ G → G = F) → F.card = 1 := by
    decide
  exact key F hF.1 hF.2

/-- The augmentation of two points has rank `1`. -/
theorem rank_boundaryMatrix_twoPoints : (boundaryMatrix twoPoints 0).rank = 1 := by
  apply le_antisymm
  · have := Matrix.rank_le_card_height (boundaryMatrix twoPoints 0)
    have h1 : (facesOfCard twoPoints 0).card = 1 := by decide
    simpa [h1] using this
  · rw [Nat.one_le_iff_ne_zero, Ne, Matrix.rank, Submodule.finrank_eq_zero]
    intro h
    have hmem : (boundaryMatrix twoPoints 0).mulVecLin (fun _ => 1) ∈
        LinearMap.range (boundaryMatrix twoPoints 0).mulVecLin := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, Matrix.mulVecLin_apply] at hmem
    have := congrFun hmem ⟨∅, by decide⟩
    revert this
    have hs : facesOfCard twoPoints (0 + 1) = {{0}, {1}} := by decide
    simp only [Matrix.mulVec, dotProduct, boundaryMatrix, mul_one, Pi.zero_apply]
    rw [Finset.sum_coe_sort (facesOfCard twoPoints (0 + 1))
      (fun σ => ∑ v ∈ σ, if σ.erase v = ∅ then (-1 : ℚ) ^ (σ.filter (· < v)).card else 0), hs]
    simp [Finset.filter_singleton]

/-- Two points are Cohen–Macaulay over `ℚ`. -/
theorem isCohenMacaulayOverRat_twoPoints : IsCohenMacaulayOverRat twoPoints := by
  intro F hF k hk
  have hF' : F = ∅ ∨ F = {0} ∨ F = {1} := by simpa using hF
  rcases hF' with rfl | rfl | rfl
  · have hlink : link twoPoints ∅ = twoPoints := by decide
    rw [hlink] at hk ⊢
    have htop : topCard twoPoints = 1 := rfl
    have hk0 : k = 0 := by omega
    subst hk0
    have hcard : (facesOfCard twoPoints 0).card = 1 := by decide
    simp [reducedBetti, hcard, rank_boundaryMatrix_twoPoints]
  · have hlink : link twoPoints {0} = {∅} := by decide
    rw [hlink] at hk
    exact absurd hk (by simp [topCard])
  · have hlink : link twoPoints {1} = {∅} := by decide
    rw [hlink] at hk
    exact absurd hk (by simp [topCard])

-- The Čech cohomology of `ℚ[x, y] ⧸ (x y)` vanishes in degree `0`.
example : MathlibExt.RingTheory.CechComplex.IsCechAcyclicAt (vertexVar twoPoints)
    (faceRing ℚ twoPoints) 0 :=
  isCechAcyclicAt_faceRing isSimplicialComplex_twoPoints isCohenMacaulayOverRat_twoPoints
    card_eq_one_of_isFacet_twoPoints Nat.one_pos

-- `ℚ[x, y] ⧸ (x y)` has a regular linear form, although it is not a domain.
example : ∃ ℓ : List (MvPolynomial (vertexSet twoPoints) ℚ),
    ℓ.length = 1 ∧ IsLinearRegularSequence ℚ twoPoints ℓ :=
  exists_isLinearRegularSequence_of_isCohenMacaulayOverRat isSimplicialComplex_twoPoints
    isCohenMacaulayOverRat_twoPoints card_eq_one_of_isFacet_twoPoints

-- In the localization of `ℚ[x, y] ⧸ (x y)` at `x`, the class of `y` is zero: it is killed by `x`,
-- which is a unit there. `faceRingFrac_eq_faceRingFrac_iff` reduces this to the vanishing of the
-- Laurent coefficients of `y` at every vector whose support together with `{0}` is a face.
example : faceRingFrac (K := twoPoints) {0} (vertexVar twoPoints 1) 0 =
    faceRingFrac {0} 0 0 := by
  rw [faceRingFrac_eq_faceRingFrac_iff isSimplicialComplex_twoPoints (by decide)]
  intro a ha
  rw [laurentCoeff_zero]
  have hV1 : (1 : ℕ) ∈ vertexSet twoPoints := by decide
  rw [vertexVar, dite_eq_left hV1, X, laurentCoeff_monomial, ite_eq_right]
  intro h
  have h1 : (a + ((0 : ℕ) : ℤ) • indZ twoPoints {0}) ⟨1, hV1⟩ = 1 := by
    rw [h]
    simp
  have hmem : (1 : ℕ) ∈ suppN a ∪ {0} := by
    refine Finset.mem_union_left _ (mem_suppN.mpr ⟨hV1, ?_⟩)
    simp at h1
    omega
  have hsub : ({0, 1} : Finset ℕ) ⊆ suppN a ∪ {0} := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    · rw [Finset.mem_singleton.mp hn]
      exact hmem
  exact absurd (isSimplicialComplex_twoPoints _ ha _ hsub) (by decide)

/-! ### The full triangle: three linear forms -/

/-- The full triangle: all subsets of `{0, 1, 2}`. -/
abbrev triangle : Finset (Finset ℕ) := ({0, 1, 2} : Finset ℕ).powerset

theorem isSimplicialComplex_triangle : IsSimplicialComplex triangle := by
  unfold IsSimplicialComplex
  decide

theorem card_eq_three_of_isFacet_triangle (F : Finset ℕ) (hF : IsFacet triangle F) :
    F.card = 3 := by
  have key : ∀ F ∈ triangle, (∀ G ∈ triangle, F ⊆ G → G = F) → F.card = 3 := by
    decide
  exact key F hF.1 hF.2

/-- Every link of a nonmaximal face of the full triangle is a cone. -/
theorem exists_cone_link_triangle : ∀ F ∈ triangle, F ≠ {0, 1, 2} → ∃ v ∈ ({0, 1, 2} : Finset ℕ),
    (∀ G ∈ link triangle F, v ∉ G → insert v G ∈ link triangle F) ∧
    (∀ G ∈ link triangle F, v ∈ G → G.erase v ∈ link triangle F) ∧
    (∀ G ∈ link triangle F, ∀ w ∈ G, w ≠ v → v < w) := by
  decide

/-- The full triangle is Cohen–Macaulay over `ℚ`: every link is a cone or `{∅}`. -/
theorem isCohenMacaulayOverRat_triangle : IsCohenMacaulayOverRat triangle := by
  intro F hF k hk
  by_cases h3 : F = {0, 1, 2}
  · subst h3
    have hlink : link triangle {0, 1, 2} = {∅} := by decide
    rw [hlink] at hk
    exact absurd hk (by simp [topCard])
  obtain ⟨v, -, h1, h2, h3⟩ := exists_cone_link_triangle F hF h3
  have hL := MathlibExt.Combinatorics.StanleyReisner.isSimplicialComplex_link
    isSimplicialComplex_triangle F
  exact MathlibExt.AlgebraicTopology.SimplicialComplex.reducedBetti_eq_zero_of_isConeWithApex
    (fun _ _ σ hσ τ _ hτ => hL σ hσ τ hτ) ⟨h1, h2, h3⟩ k

-- The face ring `ℚ[x, y, z]` of the full triangle has a regular sequence of three linear forms.
example : ∃ ℓ : List (MvPolynomial (vertexSet triangle) ℚ),
    ℓ.length = 3 ∧ IsLinearRegularSequence ℚ triangle ℓ :=
  exists_isLinearRegularSequence_of_isCohenMacaulayOverRat isSimplicialComplex_triangle
    isCohenMacaulayOverRat_triangle card_eq_three_of_isFacet_triangle

end MathlibExtTest.Combinatorics.StanleyReisner.Reisner
