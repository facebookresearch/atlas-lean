/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Barycentric coordinates on a finite geometric simplicial complex

For a geometric simplicial complex `K` in a real vector space `E`, a point of the closed simplex
spanned by a face `s` is a convex combination `∑ v ∈ s, w v • v` of the vertices of `s`; since
`s` is affinely independent the weights `w` are unique. We record weights as functions `E → ℝ`
that vanish off `s`.

* `Geometry.SimplicialComplex.simplexWeights s`: the nonnegative functions `E → ℝ` vanishing off
  `s` whose values on `s` sum to `1`.
* `Geometry.SimplicialComplex.weights K`: the union of `simplexWeights s` over the faces of `K`.
* `Geometry.SimplicialComplex.pointOfWeights hK w`: the point `∑ v, w v • v`, summed over all
  vertices of a complex `K` with finitely many faces.
* `Geometry.SimplicialComplex.baryHomeo hK`: for finitely many faces, `pointOfWeights` is a
  homeomorphism from `K.weights` (with the product topology of `E → ℝ`) onto `K.space`.
* `Geometry.SimplicialComplex.baryCoord hK`: the inverse map, the global barycentric coordinates,
  which are continuous on `K.space`.

We also prove that the underlying space of a complex with finitely many faces is compact, and
closed when `E` is Hausdorff.
-/

@[expose] public section

open Finset Set

namespace Geometry.SimplicialComplex

section Weights

variable {E : Type*} {s t : Finset E} {w w' : E → ℝ}

/-- **Barycentric weights of a simplex.** For a finite set `s`, `simplexWeights s` is the set of
functions `w : E → ℝ` with `0 ≤ w v` for every `v`, `w v = 0` for every `v ∉ s`, and
`∑ v ∈ s, w v = 1`. -/
def simplexWeights (s : Finset E) : Set (E → ℝ) :=
  {w | (∀ v, 0 ≤ w v) ∧ (∀ v ∉ s, w v = 0) ∧ ∑ v ∈ s, w v = 1}

/-- If `w ∈ simplexWeights s` and `s ⊆ t`, then `∑ v ∈ t, w v • g v = ∑ v ∈ s, w v • g v` for
every `g : E → M` with values in a real module `M`. -/
theorem sum_smul_eq_of_mem_simplexWeights {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (hw : w ∈ simplexWeights s) (hst : s ⊆ t) (g : E → M) :
    ∑ v ∈ t, w v • g v = ∑ v ∈ s, w v • g v :=
  (Finset.sum_subset hst fun v _ hv => by rw [hw.2.1 v hv, zero_smul]).symm

/-- If `s ⊆ t`, then `simplexWeights s ⊆ simplexWeights t`. -/
theorem simplexWeights_mono (hst : s ⊆ t) : simplexWeights s ⊆ simplexWeights t := by
  intro w hw
  refine ⟨hw.1, fun v hv => hw.2.1 v fun h => hv (hst h), ?_⟩
  have := sum_smul_eq_of_mem_simplexWeights hw hst (fun _ => (1 : ℝ))
  simpa [hw.2.2] using this

/-- The set `simplexWeights s` is convex in `E → ℝ`. -/
theorem convex_simplexWeights (s : Finset E) : Convex ℝ (simplexWeights s) := by
  intro w hw w' hw' a b ha hb hab
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hw.1 v)) (mul_nonneg hb (hw'.1 v))
  · simp [hw.2.1 v hv, hw'.2.1 v hv]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2.2, hw'.2.2, hab]

/-- The set `simplexWeights s` is compact in `E → ℝ` with the product topology. -/
theorem isCompact_simplexWeights (s : Finset E) : IsCompact (simplexWeights s) := by
  have h1 : IsClosed {w : E → ℝ | ∀ v, 0 ≤ w v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have h2 : IsClosed {w : E → ℝ | ∀ v ∉ s, w v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const
  have h3 : IsClosed {w : E → ℝ | ∑ v ∈ s, w v = 1} :=
    isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (h1.inter (h2.inter h3)) fun w hw => Set.mem_univ_pi.2 fun v => ⟨hw.1 v, ?_⟩
  by_cases hv : v ∈ s
  · rw [← hw.2.2]
    exact Finset.single_le_sum (fun i _ => hw.1 i) hv
  · rw [hw.2.1 v hv]
    exact zero_le_one

/-- If `w, w' ∈ simplexWeights s` and `w' v ≤ w v` for every `v`, then `w' = w`. -/
theorem eq_of_mem_simplexWeights_of_le (hw : w ∈ simplexWeights s)
    (hw' : w' ∈ simplexWeights s) (h : ∀ v, w' v ≤ w v) : w' = w := by
  have := (Finset.sum_eq_sum_iff_of_le fun v _ => h v).1 (by rw [hw.2.2, hw'.2.2])
  funext v
  by_cases hv : v ∈ s
  · exact this v hv
  · rw [hw.2.1 v hv, hw'.2.1 v hv]

/-- If `w ∈ simplexWeights s` and `w v = 0`, then `w ∈ simplexWeights (s.erase v)`. -/
theorem mem_simplexWeights_erase [DecidableEq E] (hw : w ∈ simplexWeights s) {v : E}
    (hv : w v = 0) : w ∈ simplexWeights (s.erase v) := by
  refine ⟨hw.1, fun u hu => ?_, ?_⟩
  · by_cases huv : u = v
    · rw [huv, hv]
    · exact hw.2.1 u fun h => hu (Finset.mem_erase.2 ⟨huv, h⟩)
  · rw [Finset.sum_erase _ hv]
    exact hw.2.2

variable [AddCommGroup E] [Module ℝ E]

/-- If `w ∈ simplexWeights s`, then `∑ v ∈ s, w v • v` lies in the convex hull of `s`. -/
theorem sum_smul_mem_convexHull (hw : w ∈ simplexWeights s) :
    ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) :=
  Finset.mem_convexHull'.2 ⟨w, fun y _ => hw.1 y, hw.2.2, rfl⟩

/-- Every point `x` of the convex hull of `s` is `∑ v ∈ s, w v • v` for some
`w ∈ simplexWeights s`. -/
theorem exists_mem_simplexWeights {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w ∈ simplexWeights s, ∑ v ∈ s, w v • v = x := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  refine ⟨fun v => if v ∈ s then w v else 0, ⟨fun v => ?_, fun v hv => by simp [hv], ?_⟩, ?_⟩
  · by_cases h : v ∈ s
    · simpa [h] using hw0 v h
    · simp [h]
  · simpa [Finset.sum_ite_mem] using hw1
  · simpa [ite_smul, Finset.sum_ite_mem] using hwx

/-- **Uniqueness of barycentric weights.** If `s` is affinely independent,
`w, w' ∈ simplexWeights s` and `∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v`, then `w = w'`. -/
theorem eq_of_mem_simplexWeights (hs : AffineIndependent ℝ ((↑) : s → E))
    (hw : w ∈ simplexWeights s) (hw' : w' ∈ simplexWeights s)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) : w = w' := by
  have key := hs.eq_zero_of_sum_eq_zero_subtype (w := w - w')
    (by simp [Finset.sum_sub_distrib, hw.2.2, hw'.2.2])
    (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext v
  by_cases hv : v ∈ s
  · exact sub_eq_zero.1 (key v hv)
  · rw [hw.2.1 v hv, hw'.2.1 v hv]

end Weights

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {s : Finset E}
  {w : E → ℝ}

/-- **Barycentric weights of a complex.** For a geometric simplicial complex `K`, `K.weights` is
the union over the faces `s` of `K` of `simplexWeights s`: the nonnegative functions `E → ℝ`
that vanish off some face of `K` and sum to `1` over it. -/
def weights (K : SimplicialComplex ℝ E) : Set (E → ℝ) :=
  ⋃ s ∈ K.faces, simplexWeights s

/-- `w ∈ K.weights` if and only if `w ∈ simplexWeights s` for some face `s` of `K`. -/
theorem mem_weights : w ∈ K.weights ↔ ∃ s ∈ K.faces, w ∈ simplexWeights s := by
  simp [weights]

/-- If `K` has finitely many faces, then `K.weights` is compact in `E → ℝ` with the product
topology. -/
theorem isCompact_weights (hK : K.faces.Finite) : IsCompact K.weights :=
  hK.isCompact_biUnion fun s _ => isCompact_simplexWeights s

omit [Module ℝ E] in
/-- A geometric simplicial complex with finitely many faces has finitely many vertices. -/
theorem vertices_finite {𝕜 : Type*} [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]
    {K : SimplicialComplex 𝕜 E} (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [vertices_eq]
  exact hK.biUnion fun s _ => s.finite_toSet

/-- **Vertices of a finite complex.** If `K` has finitely many faces, `vertexFinset hK` is the
finite set of vertices of `K`. -/
noncomputable def vertexFinset (hK : K.faces.Finite) : Finset E :=
  (vertices_finite hK).toFinset

/-- Every face of a complex `K` with finitely many faces is contained in `vertexFinset hK`. -/
theorem subset_vertexFinset (hK : K.faces.Finite) (hs : s ∈ K.faces) : s ⊆ vertexFinset hK :=
  fun v hv => (vertices_finite hK).mem_toFinset.2 (mem_vertices.2
    (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)))

/-- **Point of given barycentric weights.** If `K` has finitely many faces, then for
`w : E → ℝ`, `pointOfWeights hK w = ∑ v ∈ vertexFinset hK, w v • v`. -/
noncomputable def pointOfWeights (hK : K.faces.Finite) (w : E → ℝ) : E :=
  ∑ v ∈ vertexFinset hK, w v • v

/-- If `s` is a face of `K` and `w ∈ simplexWeights s`, then
`pointOfWeights hK w = ∑ v ∈ s, w v • v`. -/
theorem pointOfWeights_eq (hK : K.faces.Finite) (hs : s ∈ K.faces) (hw : w ∈ simplexWeights s) :
    pointOfWeights hK w = ∑ v ∈ s, w v • v :=
  sum_smul_eq_of_mem_simplexWeights hw (subset_vertexFinset hK hs) id

/-- `pointOfWeights hK (a • w + b • w') = a • pointOfWeights hK w + b • pointOfWeights hK w'`
for all real numbers `a`, `b` and all `w, w' : E → ℝ`. -/
theorem pointOfWeights_add_smul (hK : K.faces.Finite) (a b : ℝ) (w w' : E → ℝ) :
    pointOfWeights hK (a • w + b • w') = a • pointOfWeights hK w + b • pointOfWeights hK w' := by
  simp [pointOfWeights, Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul]

/-- If `w ∈ K.weights`, then `pointOfWeights hK w ∈ K.space`. -/
theorem pointOfWeights_mem_space (hK : K.faces.Finite) (hw : w ∈ K.weights) :
    pointOfWeights hK w ∈ K.space := by
  obtain ⟨s, hs, hw⟩ := mem_weights.1 hw
  rw [pointOfWeights_eq hK hs hw]
  exact convexHull_subset_space hs (sum_smul_mem_convexHull hw)

/-- Every point `x ∈ K.space` is `pointOfWeights hK w` for some `w ∈ K.weights`. -/
theorem exists_mem_weights_pointOfWeights_eq (hK : K.faces.Finite) {x : E} (hx : x ∈ K.space) :
    ∃ w ∈ K.weights, pointOfWeights hK w = x := by
  obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
  obtain ⟨w, hw, rfl⟩ := exists_mem_simplexWeights hx
  exact ⟨w, mem_weights.2 ⟨s, hs, hw⟩, pointOfWeights_eq hK hs hw⟩

/-- **Uniqueness of barycentric coordinates.** The map `pointOfWeights hK` is injective on
`K.weights`. -/
theorem injOn_pointOfWeights (hK : K.faces.Finite) : Set.InjOn (pointOfWeights hK) K.weights := by
  classical
  intro w₁ hw₁ w₂ hw₂ h
  obtain ⟨s, hs, hw₁⟩ := mem_weights.1 hw₁
  obtain ⟨t, ht, hw₂⟩ := mem_weights.1 hw₂
  rw [pointOfWeights_eq hK hs hw₁, pointOfWeights_eq hK ht hw₂] at h
  have hx : ∑ v ∈ s, w₁ v • v ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht
      ⟨sum_smul_mem_convexHull hw₁, h ▸ sum_smul_mem_convexHull hw₂⟩
  obtain ⟨w₃, hw₃, hx₃⟩ := exists_mem_simplexWeights hx
  have e₁ : w₃ = w₁ := eq_of_mem_simplexWeights (K.indep hs)
    (simplexWeights_mono Finset.inter_subset_left hw₃) hw₁
    (by rw [← hx₃, sum_smul_eq_of_mem_simplexWeights hw₃ Finset.inter_subset_left])
  have e₂ : w₃ = w₂ := eq_of_mem_simplexWeights (K.indep ht)
    (simplexWeights_mono Finset.inter_subset_right hw₃) hw₂
    (by rw [← h, ← hx₃, sum_smul_eq_of_mem_simplexWeights hw₃ Finset.inter_subset_right])
  rw [← e₁, e₂]

/-- The image of `K.weights` under `pointOfWeights hK` is `K.space`. -/
theorem pointOfWeights_image_weights (hK : K.faces.Finite) :
    pointOfWeights hK '' K.weights = K.space := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact pointOfWeights_mem_space hK hw
  · intro hx
    exact exists_mem_weights_pointOfWeights_eq hK hx

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The map `pointOfWeights hK : (E → ℝ) → E` is continuous for the product topology. -/
theorem continuous_pointOfWeights (hK : K.faces.Finite) : Continuous (pointOfWeights hK) :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

/-- The underlying space of a geometric simplicial complex with finitely many faces, in a
topological vector space over `ℝ`, is compact. -/
theorem isCompact_space (hK : K.faces.Finite) : IsCompact K.space :=
  pointOfWeights_image_weights hK ▸ (isCompact_weights hK).image (continuous_pointOfWeights hK)

/-- The underlying space of a geometric simplicial complex with finitely many faces is a compact
space in the subspace topology. -/
theorem compactSpace_space (hK : K.faces.Finite) : CompactSpace K.space :=
  isCompact_iff_compactSpace.1 (isCompact_space hK)

/-- The underlying space of a geometric simplicial complex with finitely many faces, in a
Hausdorff topological vector space over `ℝ`, is closed. -/
theorem isClosed_space [T2Space E] (hK : K.faces.Finite) : IsClosed K.space :=
  (isCompact_space hK).isClosed

/-- **Barycentric homeomorphism.** For a geometric simplicial complex `K` with finitely many
faces in a Hausdorff topological vector space over `ℝ`, the map `w ↦ pointOfWeights hK w` is a
homeomorphism from `K.weights` (with the subspace topology of the product topology on `E → ℝ`)
onto `K.space`. -/
noncomputable def baryHomeo [T2Space E] (hK : K.faces.Finite) : K.weights ≃ₜ K.space :=
  haveI : CompactSpace K.weights := isCompact_iff_compactSpace.1 (isCompact_weights hK)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun w => ⟨pointOfWeights hK w, pointOfWeights_mem_space hK w.2⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (injOn_pointOfWeights hK w₁.2 w₂.2 (congrArg Subtype.val h)),
        fun x => by
          obtain ⟨w, hw, hx⟩ := exists_mem_weights_pointOfWeights_eq hK x.2
          exact ⟨⟨w, hw⟩, Subtype.ext hx⟩⟩)
    (((continuous_pointOfWeights hK).comp continuous_subtype_val).subtype_mk
      fun w => pointOfWeights_mem_space hK w.2)

/-- `baryHomeo hK w = pointOfWeights hK w` as points of `E`. -/
theorem coe_baryHomeo_apply [T2Space E] (hK : K.faces.Finite) (w : K.weights) :
    (baryHomeo hK w : E) = pointOfWeights hK w := rfl

/-- **Barycentric coordinates.** For a geometric simplicial complex `K` with finitely many faces
in a Hausdorff topological vector space over `ℝ` and `x ∈ K.space`, `baryCoord hK x : E → ℝ` is
the unique `w ∈ K.weights` with `pointOfWeights hK w = x`; its value at a vertex `v` is the
barycentric coordinate of `x` with respect to `v`. -/
noncomputable def baryCoord [T2Space E] (hK : K.faces.Finite) (x : K.space) : E → ℝ :=
  ((baryHomeo hK).symm x : E → ℝ)

variable [T2Space E]

/-- The barycentric coordinate map `baryCoord hK : K.space → (E → ℝ)` is continuous for the
product topology. -/
theorem continuous_baryCoord (hK : K.faces.Finite) : Continuous (baryCoord hK) :=
  continuous_subtype_val.comp (baryHomeo hK).symm.continuous

/-- For every `x ∈ K.space`, `baryCoord hK x ∈ K.weights`. -/
theorem baryCoord_mem_weights (hK : K.faces.Finite) (x : K.space) :
    baryCoord hK x ∈ K.weights :=
  ((baryHomeo hK).symm x).2

/-- For every `x ∈ K.space`, `pointOfWeights hK (baryCoord hK x) = x`. -/
theorem pointOfWeights_baryCoord (hK : K.faces.Finite) (x : K.space) :
    pointOfWeights hK (baryCoord hK x) = x := by
  rw [baryCoord, ← coe_baryHomeo_apply, Homeomorph.apply_symm_apply]

/-- If `w ∈ K.weights` and `pointOfWeights hK w = x`, then `baryCoord hK x = w`. -/
theorem baryCoord_eq (hK : K.faces.Finite) {x : K.space} (hw : w ∈ K.weights)
    (hx : pointOfWeights hK w = x) : baryCoord hK x = w :=
  injOn_pointOfWeights hK (baryCoord_mem_weights hK x) hw (by rw [pointOfWeights_baryCoord, hx])

/-- If `s` is a face of `K`, `w ∈ simplexWeights s` and `∑ v ∈ s, w v • v = x`, then
`baryCoord hK x = w`. -/
theorem baryCoord_eq_of_mem_simplexWeights (hK : K.faces.Finite) {x : K.space}
    (hs : s ∈ K.faces) (hw : w ∈ simplexWeights s) (hx : ∑ v ∈ s, w v • v = x) :
    baryCoord hK x = w :=
  baryCoord_eq hK (mem_weights.2 ⟨s, hs, hw⟩) (by rw [pointOfWeights_eq hK hs hw, hx])

/-- If `s` is a face of `K` and `x` lies in the convex hull of `s`, then
`baryCoord hK x ∈ simplexWeights s`. -/
theorem baryCoord_mem_simplexWeights (hK : K.faces.Finite) {x : K.space} (hs : s ∈ K.faces)
    (hx : (x : E) ∈ convexHull ℝ (s : Set E)) : baryCoord hK x ∈ simplexWeights s := by
  obtain ⟨w, hw, hwx⟩ := exists_mem_simplexWeights hx
  rw [baryCoord_eq_of_mem_simplexWeights hK hs hw hwx]
  exact hw

end Geometry.SimplicialComplex
