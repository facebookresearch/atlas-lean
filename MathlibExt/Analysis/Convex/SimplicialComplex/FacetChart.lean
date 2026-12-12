/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplicialComplex.StarDeformation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean charts at barycenters of facets

Let `K` be a geometric simplicial complex with finitely many faces in a Hausdorff topological
vector space over `ℝ`, and let `σ` be a facet of `K`. The points of `K.space` whose barycentric
coordinates are positive at every vertex of `σ` form an open subset of `K.space` (the open
simplex of `σ`), which contains the barycenter of `σ` and is homeomorphic to the open subset
`{y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}` of `EuclideanSpace ℝ (Fin (σ.card - 1))`
(`Geometry.SimplicialComplex.exists_isOpen_homeomorph_of_mem_facets`).
-/

@[expose] public section

open Finset Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E} {σ : Finset E}

/-- If `σ` is a facet of `K` and `x ∈ K.space` has `0 < baryCoord hK x v` for every `v ∈ σ`,
then `baryCoord hK x ∈ simplexWeights σ`. -/
theorem baryCoord_mem_simplexWeights_of_mem_facets (hK : K.faces.Finite) (hσ : σ ∈ K.facets)
    {x : K.space} (hx : ∀ v ∈ σ, 0 < baryCoord hK x v) : baryCoord hK x ∈ simplexWeights σ := by
  obtain ⟨G, hG, hw⟩ := mem_weights.1 (baryCoord_mem_weights hK x)
  have hσG : σ ⊆ G := fun v hv => by
    by_contra hvG
    exact (hx v hv).ne' (hw.2.1 v hvG)
  rwa [(mem_facets.1 hσ).2 G hG hσG]

/-- For a complex `K` with finitely many faces and a finite set `σ`, the set of `x ∈ K.space`
with `0 < baryCoord hK x v` for every `v ∈ σ` is open in `K.space`. -/
theorem isOpen_setOf_baryCoord_pos (hK : K.faces.Finite) (σ : Finset E) :
    IsOpen {x : K.space | ∀ v ∈ σ, 0 < baryCoord hK x v} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun v _ =>
    isOpen_lt continuous_const ((continuous_apply v).comp (continuous_baryCoord hK))

/-- **Facet chart.** Let `K` be a geometric simplicial complex with finitely many faces in a
Hausdorff topological vector space over `ℝ`, and let `σ` be a facet of `K`. There are an open
set `U ⊆ K.space` containing the barycenter `σ.centroid ℝ id` of `σ` and an open set
`V ⊆ EuclideanSpace ℝ (Fin (σ.card - 1))` with `U` homeomorphic to `V`. -/
theorem exists_isOpen_homeomorph_of_mem_facets (hK : K.faces.Finite) (hσ : σ ∈ K.facets) :
    ∃ (U : Set K.space) (V : Set (EuclideanSpace ℝ (Fin (σ.card - 1)))), IsOpen U ∧ IsOpen V ∧
      (⟨σ.centroid ℝ id, centroid_mem_space (facets_subset hσ)⟩ : K.space) ∈ U ∧
      Nonempty (U ≃ₜ V) := by
  classical
  have hσf := facets_subset hσ
  have hne := K.nonempty_of_mem_faces hσf
  obtain ⟨v₀, hv₀⟩ := hne
  let e : ↥(σ.erase v₀) ≃ Fin (σ.card - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_erase_of_mem hv₀])
  let U : Set K.space := {x | ∀ v ∈ σ, 0 < baryCoord hK x v}
  let V : Set (EuclideanSpace ℝ (Fin (σ.card - 1))) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}
  have hcy : ∀ i, Continuous fun y : EuclideanSpace ℝ (Fin (σ.card - 1)) => y i :=
    fun i => PiLp.continuous_apply 2 _ i
  have hV : IsOpen V := by
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin (σ.card - 1)) | ∀ i, 0 < y i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcy i)
    exact h1.inter (isOpen_lt (continuous_finsetSum Finset.univ fun i _ => hcy i)
      (continuous_const (y := (1 : ℝ))))
  -- the inverse chart on weights
  let θ : EuclideanSpace ℝ (Fin (σ.card - 1)) → E → ℝ := fun y v =>
    if h : v ∈ σ.erase v₀ then y (e ⟨v, h⟩) else if v = v₀ then 1 - ∑ i, y i else 0
  have hθ_erase : ∀ y, ∑ u ∈ σ.erase v₀, θ y u = ∑ i, y i := by
    intro y
    rw [← Finset.sum_coe_sort, ← e.sum_comp (fun i => y i)]
    exact Finset.sum_congr rfl fun u _ => dite_eq_left u.2
  have hθ1 : ∀ y v (h : v ∈ σ.erase v₀), θ y v = y (e ⟨v, h⟩) := fun y v h => dite_eq_left h
  have hθ2 : ∀ y, θ y v₀ = 1 - ∑ i, y i := fun y => by
    simp only [θ, dite_eq_right (Finset.notMem_erase v₀ σ)]
    simp
  have hθ3 : ∀ y, ∀ v ∉ σ, θ y v = 0 := fun y v hv => by
    have h1 : v ∉ σ.erase v₀ := fun h => hv (Finset.mem_of_mem_erase h)
    have h2 : v ≠ v₀ := fun h => hv (h ▸ hv₀)
    simp only [θ, dite_eq_right h1, ite_eq_right h2]
  have hθ_pos : ∀ y ∈ V, ∀ v ∈ σ, 0 < θ y v := by
    intro y hy v hv
    by_cases h : v ∈ σ.erase v₀
    · rw [hθ1 y v h]
      exact hy.1 _
    · have : v = v₀ := by
        by_contra h'
        exact h (Finset.mem_erase.2 ⟨h', hv⟩)
      rw [this, hθ2]
      exact sub_pos.2 hy.2
  have hθ_mem : ∀ y ∈ V, θ y ∈ simplexWeights σ := by
    intro y hy
    refine ⟨fun v => ?_, hθ3 y, ?_⟩
    · by_cases hv : v ∈ σ
      · exact (hθ_pos y hy v hv).le
      · rw [hθ3 y v hv]
    · rw [← Finset.add_sum_erase σ _ hv₀, hθ_erase, hθ2, sub_add_cancel]
  have hθc : Continuous θ := by
    refine continuous_pi fun v => ?_
    by_cases h : v ∈ σ.erase v₀
    · exact (hcy _).congr fun y => (hθ1 y v h).symm
    · by_cases h' : v = v₀
      · exact ((continuous_const (y := (1 : ℝ))).sub
          (continuous_finsetSum Finset.univ fun i _ => hcy i)).congr fun y => by rw [h', hθ2]; rfl
      · have hv : v ∉ σ := fun hv => h (Finset.mem_erase.2 ⟨h', hv⟩)
        exact continuous_const.congr fun y => (hθ3 y v hv).symm
  -- the chart
  let φ : K.space → EuclideanSpace ℝ (Fin (σ.card - 1)) := fun x =>
    WithLp.toLp 2 fun i => baryCoord hK x (e.symm i)
  have hφ_apply : ∀ x i, φ x i = baryCoord hK x (e.symm i) := fun x i => rfl
  have hφ_sum : ∀ x ∈ U, ∑ i, φ x i = 1 - baryCoord hK x v₀ := by
    intro x hx
    have hw := baryCoord_mem_simplexWeights_of_mem_facets hK hσ hx
    simp only [hφ_apply]
    rw [e.symm.sum_comp (fun u => baryCoord hK x u), Finset.sum_coe_sort,
      Finset.sum_erase_eq_sub hv₀, hw.2.2]
  have hφV : ∀ x ∈ U, φ x ∈ V := fun x hx =>
    ⟨fun i => by
      rw [hφ_apply]
      exact hx _ (Finset.mem_of_mem_erase (e.symm i).2), by
      rw [hφ_sum x hx]
      exact sub_lt_self 1 (hx v₀ hv₀)⟩
  have hφc : Continuous φ := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_apply _).comp (continuous_baryCoord hK))
  have hpt : ∀ y ∈ V, pointOfWeights hK (θ y) ∈ K.space := fun y hy =>
    pointOfWeights_mem_space hK (mem_weights.2 ⟨σ, hσf, hθ_mem y hy⟩)
  have hbθ : ∀ (y) (hy : y ∈ V), baryCoord hK ⟨_, hpt y hy⟩ = θ y := fun y hy =>
    baryCoord_eq hK (mem_weights.2 ⟨σ, hσf, hθ_mem y hy⟩) rfl
  have hθU : ∀ (y) (hy : y ∈ V), (⟨_, hpt y hy⟩ : K.space) ∈ U := fun y hy v hv => by
    rw [hbθ y hy]
    exact hθ_pos y hy v hv
  refine ⟨U, V, isOpen_setOf_baryCoord_pos hK σ, hV, fun v hv => ?_, ⟨
    { toFun := fun x => ⟨φ x, hφV x x.2⟩
      invFun := fun y => ⟨⟨_, hpt y y.2⟩, hθU y y.2⟩
      left_inv := fun x => ?_
      right_inv := fun y => ?_
      continuous_toFun := (hφc.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (((continuous_pointOfWeights hK).comp
        (hθc.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }⟩⟩
  · rw [baryCoord_centroid hK hσf, centroidWeightsIndicator_apply_of_mem hv]
    exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨v₀, hv₀⟩))
  · have hw := baryCoord_mem_simplexWeights_of_mem_facets hK hσ x.2
    have key : θ (φ x) = baryCoord hK x := by
      funext v
      by_cases h : v ∈ σ.erase v₀
      · rw [hθ1 _ v h, hφ_apply, Equiv.symm_apply_apply]
      · by_cases h' : v = v₀
        · rw [h', hθ2, hφ_sum x x.2, sub_sub_cancel]
        · have hv : v ∉ σ := fun hv => h (Finset.mem_erase.2 ⟨h', hv⟩)
          rw [hθ3 _ v hv, hw.2.1 v hv]
    refine Subtype.ext (Subtype.ext ?_)
    change pointOfWeights hK (θ (φ x)) = x
    rw [key, pointOfWeights_baryCoord]
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    change φ ⟨_, hpt y y.2⟩ i = (y : EuclideanSpace ℝ (Fin (σ.card - 1))) i
    rw [hφ_apply, hbθ y y.2, hθ1 _ _ (e.symm i).2]
    simp

end Geometry.SimplicialComplex
