/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplicialComplex.Barycentric
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Star deformation away from a face of a finite simplicial complex

Let `K` be a geometric simplicial complex with finitely many faces in a Hausdorff topological
vector space over `ℝ`, and let `F` be a face of `K` with barycenter `p = F.centroid ℝ id`.

* `Geometry.SimplicialComplex.awayFrom K F`: the subcomplex of the faces of `K` that do not
  contain `F`. For a facet `F` these are all faces except `F`
  (`Geometry.SimplicialComplex.faces_awayFrom_of_mem_facets`).
* `Geometry.SimplicialComplex.awayFromHomotopyEquiv`: `K.space \ {p}` is homotopy equivalent to
  `(K.awayFrom F).space`. More precisely, `(K.awayFrom F).space ⊆ K.space \ {p}` is a strong
  deformation retract: `awayFromRetraction` restricts to the identity on it
  (`awayFromRetraction_comp_awayFromInclusion`), and `awayFromHomotopy` is a homotopy relative
  to it from the retraction to the identity.

The retraction pushes a point radially away from `p`. In barycentric coordinates `λ`, with
`μ = F.centroidWeightsIndicator ℝ` the coordinates of `p`, let `t = min_{v ∈ F} λ v / μ v`
(`faceDepth`); then `t < 1` off `p`, and the point with coordinates `(λ - t • μ) / (1 - t)`
(`retractWeights`) lies in a face that misses a vertex of `F`. The homotopy is the straight line
from the retraction to the identity, which stays in one closed face and avoids `p`.
-/

@[expose] public section

open Finset Set

namespace Geometry.SimplicialComplex

section Depth

variable {E : Type*} {F G : Finset E} {w : E → ℝ}

/-- If `F` is nonempty, then the centroid weights `F.centroidWeightsIndicator ℝ`, equal to
`(F.card : ℝ)⁻¹` on `F` and `0` off `F`, lie in `simplexWeights F`. -/
theorem centroidWeightsIndicator_mem_simplexWeights (hF : F.Nonempty) :
    F.centroidWeightsIndicator ℝ ∈ simplexWeights F := by
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · rw [centroidWeightsIndicator_def]
    exact Set.indicator_nonneg (fun _ _ => by simp [centroidWeights_apply]) v
  · rw [centroidWeightsIndicator_def, Set.indicator_of_notMem (by simpa using hv)]
  · rw [Finset.sum_congr rfl fun v hv => by
      rw [centroidWeightsIndicator_def, Set.indicator_of_mem (by simpa using hv)]]
    exact sum_centroidWeights_eq_one_of_nonempty ℝ F hF

/-- For `v ∈ F`, `F.centroidWeightsIndicator ℝ v = (F.card : ℝ)⁻¹`. -/
theorem centroidWeightsIndicator_apply_of_mem {v : E} (hv : v ∈ F) :
    F.centroidWeightsIndicator ℝ v = (F.card : ℝ)⁻¹ := by
  rw [centroidWeightsIndicator_def, Set.indicator_of_mem (by simpa using hv), centroidWeights_apply]

/-- **Depth relative to a face.** For a nonempty finite set `F` and `w : E → ℝ`,
`faceDepth hF w = min_{v ∈ F} w v * F.card`, the largest `t` with `t • μ ≤ w` on `F`, where `μ`
is `F.centroidWeightsIndicator ℝ`. -/
noncomputable def faceDepth (hF : F.Nonempty) (w : E → ℝ) : ℝ :=
  F.inf' hF fun v => w v * (F.card : ℝ)

/-- **Radial retraction of weights.** For a nonempty finite set `F` and `w : E → ℝ`, with
`t = faceDepth hF w` and `μ = F.centroidWeightsIndicator ℝ`,
`retractWeights hF w = (1 - t)⁻¹ • (w - t • μ)`. The formula is meant for `t < 1`, which holds
for every weight function of `simplexWeights G` other than `μ` (`faceDepth_lt_one`); at `t = 1`,
since `(0 : ℝ)⁻¹ = 0`, it returns the zero function, a junk value. -/
noncomputable def retractWeights (hF : F.Nonempty) (w : E → ℝ) : E → ℝ :=
  (1 - faceDepth hF w)⁻¹ • (w - faceDepth hF w • F.centroidWeightsIndicator ℝ)

/-- If `0 ≤ w v` for every `v`, then `0 ≤ faceDepth hF w`. -/
theorem faceDepth_nonneg (hF : F.Nonempty) (hw : ∀ v, 0 ≤ w v) : 0 ≤ faceDepth hF w :=
  Finset.le_inf' hF _ fun v _ => mul_nonneg (hw v) (Nat.cast_nonneg _)

/-- For `v ∈ F`, `faceDepth hF w ≤ w v * F.card`. -/
theorem faceDepth_le (hF : F.Nonempty) {v : E} (hv : v ∈ F) : faceDepth hF w ≤ w v * F.card :=
  Finset.inf'_le _ hv

/-- Some `v ∈ F` satisfies `faceDepth hF w = w v * F.card`. -/
theorem exists_faceDepth_eq (hF : F.Nonempty) : ∃ v ∈ F, faceDepth hF w = w v * F.card :=
  Finset.exists_mem_eq_inf' hF _

/-- The map `faceDepth hF : (E → ℝ) → ℝ` is continuous for the product topology. -/
theorem continuous_faceDepth (hF : F.Nonempty) : Continuous (faceDepth hF) :=
  Continuous.finset_inf'_apply hF fun v _ => (continuous_apply v).mul continuous_const

/-- If `w ∈ simplexWeights G` for some finite set `G` and `w ≠ F.centroidWeightsIndicator ℝ`,
then `faceDepth hF w < 1`. -/
theorem faceDepth_lt_one (hF : F.Nonempty) (hw : w ∈ simplexWeights G)
    (hne : w ≠ F.centroidWeightsIndicator ℝ) : faceDepth hF w < 1 := by
  classical
  by_contra! h
  refine hne (eq_of_mem_simplexWeights_of_le (s := G ∪ F) (simplexWeights_mono
    Finset.subset_union_left hw) (simplexWeights_mono Finset.subset_union_right
    (centroidWeightsIndicator_mem_simplexWeights hF)) fun v => ?_).symm
  by_cases hv : v ∈ F
  · have hc : (0 : ℝ) < F.card := Nat.cast_pos.2 (Finset.card_pos.2 hF)
    rw [centroidWeightsIndicator_apply_of_mem hv, inv_le_iff_one_le_mul₀ hc]
    exact h.trans (faceDepth_le hF hv)
  · rw [(centroidWeightsIndicator_mem_simplexWeights hF).2.1 v hv]
    exact hw.1 v

/-- With `t = faceDepth hF w` and `μ = F.centroidWeightsIndicator ℝ`,
`retractWeights hF w v = (1 - t)⁻¹ * (w v - t * μ v)`. -/
theorem retractWeights_apply (hF : F.Nonempty) (v : E) :
    retractWeights hF w v =
      (1 - faceDepth hF w)⁻¹ * (w v - faceDepth hF w * F.centroidWeightsIndicator ℝ v) := rfl

/-- If `w ∈ simplexWeights G` and `faceDepth hF w < 1`, then
`retractWeights hF w ∈ simplexWeights G`. -/
theorem retractWeights_mem_simplexWeights (hF : F.Nonempty) (hw : w ∈ simplexWeights G)
    (hd : faceDepth hF w < 1) : retractWeights hF w ∈ simplexWeights G := by
  have hμ := centroidWeightsIndicator_mem_simplexWeights hF
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.2 (Finset.card_pos.2 hF)
  have hd0 : 0 ≤ faceDepth hF w := faceDepth_nonneg hF hw.1
  have hpos : 0 < 1 - faceDepth hF w := sub_pos.2 hd
  have hle : ∀ v, faceDepth hF w * F.centroidWeightsIndicator ℝ v ≤ w v := by
    intro v
    by_cases hv : v ∈ F
    · rw [centroidWeightsIndicator_apply_of_mem hv, ← div_eq_mul_inv, div_le_iff₀ hc]
      exact faceDepth_le hF hv
    · rw [hμ.2.1 v hv, mul_zero]
      exact hw.1 v
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · rw [retractWeights_apply]
    exact mul_nonneg (inv_nonneg.2 hpos.le) (sub_nonneg.2 (hle v))
  · have h0 : faceDepth hF w * F.centroidWeightsIndicator ℝ v = 0 :=
      le_antisymm ((hle v).trans_eq (hw.2.1 v hv)) (mul_nonneg hd0 (hμ.1 v))
    rw [retractWeights_apply, hw.2.1 v hv, h0, sub_zero, mul_zero]
  · simp only [retractWeights_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.2.2]
    rcases hd0.eq_or_lt with h | h
    · rw [← h]
      simp
    · have hFG : F ⊆ G := by
        intro v hv
        by_contra hvG
        have := faceDepth_le (w := w) hF hv
        rw [hw.2.1 v hvG, zero_mul] at this
        exact absurd h this.not_gt
      rw [Finset.sum_congr rfl fun v _ => rfl, (simplexWeights_mono hFG hμ).2.2, mul_one,
        inv_mul_cancel₀ hpos.ne']

/-- If `v ∈ F` and `faceDepth hF w = w v * F.card`, then `retractWeights hF w v = 0`. -/
theorem retractWeights_apply_eq_zero (hF : F.Nonempty) {v : E} (hv : v ∈ F)
    (h : faceDepth hF w = w v * F.card) : retractWeights hF w v = 0 := by
  have hc : (F.card : ℝ) ≠ 0 := (Nat.cast_pos.2 (Finset.card_pos.2 hF)).ne'
  rw [retractWeights_apply, centroidWeightsIndicator_apply_of_mem hv, h,
    mul_inv_cancel_right₀ hc, sub_self, mul_zero]

/-- If `0 ≤ w u` for every `u` and `w v = 0` for some `v ∈ F`, then `retractWeights hF w = w`. -/
theorem retractWeights_eq_self (hF : F.Nonempty) (hw : ∀ v, 0 ≤ w v) {v : E} (hv : v ∈ F)
    (hwv : w v = 0) : retractWeights hF w = w := by
  have hd : faceDepth hF w = 0 :=
    le_antisymm ((faceDepth_le hF hv).trans_eq (by rw [hwv, zero_mul])) (faceDepth_nonneg hF hw)
  funext u
  rw [retractWeights_apply, hd]
  simp

/-- If `w ∈ simplexWeights G`, `faceDepth hF w < 1` and `s ≤ 1`, then
`(1 - s) • retractWeights hF w + s • w ≠ F.centroidWeightsIndicator ℝ`. -/
theorem homotopyWeights_ne (hF : F.Nonempty) (hw : w ∈ simplexWeights G)
    (hd : faceDepth hF w < 1) {s : ℝ} (hs1 : s ≤ 1) :
    (1 - s) • retractWeights hF w + s • w ≠ F.centroidWeightsIndicator ℝ := by
  intro h
  obtain ⟨v, hv, hvd⟩ := exists_faceDepth_eq (w := w) hF
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.2 (Finset.card_pos.2 hF)
  have hv' := congrFun h v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, retractWeights_apply_eq_zero hF hv hvd,
    mul_zero, zero_add, centroidWeightsIndicator_apply_of_mem hv] at hv'
  have h1 : s * faceDepth hF w = 1 := by
    rw [hvd, ← mul_assoc, hv', inv_mul_cancel₀ hc.ne']
  have hd0 : 0 ≤ faceDepth hF w := faceDepth_nonneg hF hw.1
  nlinarith

end Depth

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {F G : Finset E}
  {w : E → ℝ}

/-- **Subcomplex away from a face.** For a geometric simplicial complex `K` and a finite set `F`,
`K.awayFrom F` is the subcomplex of `K` whose faces are the faces `G` of `K` with `¬F ⊆ G`. -/
def awayFrom (K : SimplicialComplex ℝ E) (F : Finset E) : SimplicialComplex ℝ E where
  faces := {G | G ∈ K.faces ∧ ¬F ⊆ G}
  isRelLowerSet_faces := fun _ hG =>
    ⟨K.nonempty_of_mem_faces hG.1, fun _ hHG hH =>
      ⟨K.down_closed hG.1 hHG hH, fun hFH => hG.2 (hFH.trans hHG)⟩⟩
  indep hG := K.indep hG.1
  inter_subset_convexHull hG hH := K.inter_subset_convexHull hG.1 hH.1

/-- The faces of `K.awayFrom F` are the faces `G` of `K` with `¬F ⊆ G`. -/
theorem faces_awayFrom : (K.awayFrom F).faces = {G | G ∈ K.faces ∧ ¬F ⊆ G} := rfl

/-- `G` is a face of `K.awayFrom F` if and only if `G` is a face of `K` and `¬F ⊆ G`. -/
theorem mem_faces_awayFrom : G ∈ (K.awayFrom F).faces ↔ G ∈ K.faces ∧ ¬F ⊆ G := Iff.rfl

/-- If `F` is a facet of `K`, then the faces of `K.awayFrom F` are the faces of `K` other
than `F`. -/
theorem faces_awayFrom_of_mem_facets (hF : F ∈ K.facets) :
    (K.awayFrom F).faces = K.faces \ {F} := by
  ext G
  simp only [mem_faces_awayFrom, Set.mem_sdiff, Set.mem_singleton_iff]
  refine and_congr_right fun hG => ⟨fun h hGF => h (hGF ▸ subset_rfl), fun h hFG => h ?_⟩
  exact ((mem_facets.1 hF).2 G hG hFG).symm

/-- Every face of `K.awayFrom F` is a face of `K`. -/
theorem awayFrom_le : K.awayFrom F ≤ K := fun _ hG => hG.1

/-- The underlying space of `K.awayFrom F` is contained in that of `K`. -/
theorem space_awayFrom_subset : (K.awayFrom F).space ⊆ K.space := by
  intro x hx
  obtain ⟨G, hG, hx⟩ := mem_space_iff.1 hx
  exact convexHull_subset_space hG.1 hx

/-- For a nonempty finite set `F`,
`∑ v ∈ F, F.centroidWeightsIndicator ℝ v • v = F.centroid ℝ id`. -/
theorem sum_centroidWeightsIndicator_smul (hF : F.Nonempty) :
    ∑ v ∈ F, F.centroidWeightsIndicator ℝ v • v = F.centroid ℝ id := by
  rw [centroid_def, affineCombination_eq_linear_combination _ _ _
    (sum_centroidWeights_eq_one_of_nonempty ℝ F hF)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [centroidWeightsIndicator_apply_of_mem hv, centroidWeights_apply, id]

/-- The barycenter `F.centroid ℝ id` of a face `F` of `K` lies in the convex hull of `F`, hence
in `K.space`. -/
theorem centroid_mem_space (hF : F ∈ K.faces) : F.centroid ℝ id ∈ K.space :=
  convexHull_subset_space hF (F.centroid_mem_convexHull (K.nonempty_of_mem_faces hF))

/-- The barycenter `F.centroid ℝ id` of a face `F` of `K` does not lie in the underlying space
of `K.awayFrom F`. -/
theorem centroid_notMem_space_awayFrom (hF : F ∈ K.faces) :
    F.centroid ℝ id ∉ (K.awayFrom F).space := by
  classical
  intro hp
  have hne := K.nonempty_of_mem_faces hF
  have hμ := centroidWeightsIndicator_mem_simplexWeights hne
  obtain ⟨G, ⟨hG, hFG⟩, hpG⟩ := mem_space_iff.1 hp
  have hx : F.centroid ℝ id ∈ convexHull ℝ ((F ∩ G : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hF hG ⟨F.centroid_mem_convexHull hne, hpG⟩
  obtain ⟨w₃, hw₃, hx₃⟩ := exists_mem_simplexWeights hx
  have he : w₃ = F.centroidWeightsIndicator ℝ :=
    eq_of_mem_simplexWeights (K.indep hF) (simplexWeights_mono Finset.inter_subset_left hw₃) hμ
      (by rw [sum_smul_eq_of_mem_simplexWeights hw₃ Finset.inter_subset_left, hx₃,
        sum_centroidWeightsIndicator_smul hne])
  obtain ⟨v, hvF, hvG⟩ := Finset.not_subset.1 hFG
  have h0 : w₃ v = 0 := hw₃.2.1 v fun h => hvG (Finset.mem_inter.1 h).2
  rw [he, centroidWeightsIndicator_apply_of_mem hvF] at h0
  exact (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 hne))).ne' h0

/-- For a face `F` of `K`, `(K.awayFrom F).space ⊆ K.space \ {F.centroid ℝ id}`. -/
theorem space_awayFrom_subset_sdiff (hF : F ∈ K.faces) :
    (K.awayFrom F).space ⊆ K.space \ {F.centroid ℝ id} := fun _ hx =>
  ⟨space_awayFrom_subset hx, fun h => centroid_notMem_space_awayFrom hF (h ▸ hx)⟩

/-- If `G` is a face of `K.awayFrom F` and `w ∈ simplexWeights G`, then
`pointOfWeights hK w ∈ (K.awayFrom F).space`. -/
theorem pointOfWeights_mem_space_awayFrom (hK : K.faces.Finite)
    (hG : G ∈ (K.awayFrom F).faces) (hw : w ∈ simplexWeights G) :
    pointOfWeights hK w ∈ (K.awayFrom F).space := by
  rw [pointOfWeights_eq hK hG.1 hw]
  exact convexHull_subset_space hG (sum_smul_mem_convexHull hw)

/-- If `w ∈ K.weights` and `w ≠ F.centroidWeightsIndicator ℝ`, then
`retractWeights hF w ∈ simplexWeights G` for some face `G` of `K.awayFrom F`. -/
theorem exists_retractWeights_mem (hF : F.Nonempty) (hw : w ∈ K.weights)
    (hne : w ≠ F.centroidWeightsIndicator ℝ) :
    ∃ G ∈ (K.awayFrom F).faces, retractWeights hF w ∈ simplexWeights G := by
  classical
  obtain ⟨G, hG, hw⟩ := mem_weights.1 hw
  have hr := retractWeights_mem_simplexWeights hF hw (faceDepth_lt_one hF hw hne)
  obtain ⟨v, hv, hvd⟩ := exists_faceDepth_eq (w := w) hF
  have hr' := mem_simplexWeights_erase hr (retractWeights_apply_eq_zero hF hv hvd)
  have hne' : (G.erase v).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
    have := hr'.2.2
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  exact ⟨G.erase v, ⟨K.down_closed hG (Finset.erase_subset v G) hne',
    fun h => Finset.notMem_erase v G (h hv)⟩, hr'⟩

variable [TopologicalSpace E]

/-- **Inclusion of the subcomplex away from a face.** For a face `F` of `K`, the inclusion
`(K.awayFrom F).space → K.space \ {F.centroid ℝ id}` as a continuous map. -/
def awayFromInclusion (hF : F ∈ K.faces) :
    C(↥(K.awayFrom F).space, ↥(K.space \ {F.centroid ℝ id})) where
  toFun x := ⟨x, space_awayFrom_subset_sdiff hF x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- `awayFromInclusion hF x = x` as points of `E`. -/
theorem coe_awayFromInclusion_apply (hF : F ∈ K.faces) (x : ↥(K.awayFrom F).space) :
    (awayFromInclusion hF x : E) = x := rfl

variable [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- The barycentric coordinates of the barycenter of a face `F` of `K` are
`F.centroidWeightsIndicator ℝ`: `(F.card : ℝ)⁻¹` on `F` and `0` off `F`. -/
theorem baryCoord_centroid (hK : K.faces.Finite) (hF : F ∈ K.faces) :
    baryCoord hK ⟨F.centroid ℝ id, centroid_mem_space hF⟩ = F.centroidWeightsIndicator ℝ :=
  baryCoord_eq_of_mem_simplexWeights hK hF
    (centroidWeightsIndicator_mem_simplexWeights (K.nonempty_of_mem_faces hF))
    (sum_centroidWeightsIndicator_smul (K.nonempty_of_mem_faces hF))

/-- If `x ∈ K.space` differs from the barycenter of a face `F` of `K`, then
`baryCoord hK x ≠ F.centroidWeightsIndicator ℝ`. -/
theorem baryCoord_ne_centroidWeightsIndicator (hK : K.faces.Finite) (hF : F ∈ K.faces)
    {x : K.space} (hx : (x : E) ≠ F.centroid ℝ id) :
    baryCoord hK x ≠ F.centroidWeightsIndicator ℝ := fun h => hx <| by
  rw [← pointOfWeights_baryCoord hK x, h, pointOfWeights_eq hK hF
    (centroidWeightsIndicator_mem_simplexWeights (K.nonempty_of_mem_faces hF)),
    sum_centroidWeightsIndicator_smul (K.nonempty_of_mem_faces hF)]

/-- The barycentric coordinates `x ↦ baryCoord hK x` are continuous on
`K.space \ {F.centroid ℝ id}`. -/
theorem continuous_baryCoord_sdiff (hK : K.faces.Finite) :
    Continuous fun x : ↥(K.space \ {F.centroid ℝ id}) => baryCoord hK ⟨x.1, x.2.1⟩ :=
  (continuous_baryCoord hK).comp (continuous_subtype_val.subtype_mk _)

/-- The map `x ↦ retractWeights hF (baryCoord hK x)` is continuous on
`K.space \ {F.centroid ℝ id}` for a face `F` of `K`. -/
theorem continuous_retractWeights_baryCoord (hK : K.faces.Finite) (hF : F ∈ K.faces) :
    Continuous fun x : ↥(K.space \ {F.centroid ℝ id}) =>
      retractWeights (K.nonempty_of_mem_faces hF) (baryCoord hK ⟨x.1, x.2.1⟩) := by
  have hc := continuous_baryCoord_sdiff (F := F) hK
  have hd := (continuous_faceDepth (K.nonempty_of_mem_faces hF)).comp hc
  refine ((continuous_const.sub hd).inv₀ fun x => ?_).smul (hc.sub (hd.smul continuous_const))
  obtain ⟨G, -, hw⟩ := mem_weights.1 (baryCoord_mem_weights hK ⟨x.1, x.2.1⟩)
  exact (sub_pos.2 (faceDepth_lt_one (K.nonempty_of_mem_faces hF) hw
    (baryCoord_ne_centroidWeightsIndicator hK hF x.2.2))).ne'

/-- For a face `F` of `K` and `x ∈ K.space \ {F.centroid ℝ id}`, the point with barycentric
coordinates `retractWeights hF (baryCoord hK x)` lies in `(K.awayFrom F).space`. -/
theorem pointOfWeights_retractWeights_mem_space_awayFrom (hK : K.faces.Finite) (hF : F ∈ K.faces)
    (x : ↥(K.space \ {F.centroid ℝ id})) :
    pointOfWeights hK (retractWeights (K.nonempty_of_mem_faces hF) (baryCoord hK ⟨x.1, x.2.1⟩)) ∈
      (K.awayFrom F).space := by
  obtain ⟨G, hG, hr⟩ := exists_retractWeights_mem (K.nonempty_of_mem_faces hF)
    (baryCoord_mem_weights hK ⟨x.1, x.2.1⟩) (baryCoord_ne_centroidWeightsIndicator hK hF x.2.2)
  exact pointOfWeights_mem_space_awayFrom hK hG hr

/-- **Radial retraction away from a barycenter.** For a face `F` of a complex `K` with finitely
many faces, the continuous map `K.space \ {F.centroid ℝ id} → (K.awayFrom F).space` sending `x`
to the point with barycentric coordinates `retractWeights hF (baryCoord hK x)`. -/
noncomputable def awayFromRetraction (hK : K.faces.Finite) (hF : F ∈ K.faces) :
    C(↥(K.space \ {F.centroid ℝ id}), ↥(K.awayFrom F).space) where
  toFun x := ⟨_, pointOfWeights_retractWeights_mem_space_awayFrom hK hF x⟩
  continuous_toFun := ((continuous_pointOfWeights hK).comp
    (continuous_retractWeights_baryCoord hK hF)).subtype_mk
    (pointOfWeights_retractWeights_mem_space_awayFrom hK hF)

/-- `awayFromRetraction hK hF x` is the point with barycentric coordinates
`retractWeights hF (baryCoord hK x)`. -/
theorem coe_awayFromRetraction_apply (hK : K.faces.Finite) (hF : F ∈ K.faces)
    (x : ↥(K.space \ {F.centroid ℝ id})) :
    (awayFromRetraction hK hF x : E) =
      pointOfWeights hK (retractWeights (K.nonempty_of_mem_faces hF) (baryCoord hK ⟨x.1, x.2.1⟩)) :=
  rfl

/-- The retraction restricts to the identity on `(K.awayFrom F).space`:
`awayFromRetraction hK hF ∘ awayFromInclusion hF = id`. -/
theorem awayFromRetraction_comp_awayFromInclusion (hK : K.faces.Finite) (hF : F ∈ K.faces) :
    (awayFromRetraction hK hF).comp (awayFromInclusion hF) = ContinuousMap.id _ := by
  ext x
  obtain ⟨G, hG, hxG⟩ := mem_space_iff.1 x.2
  have hw := baryCoord_mem_simplexWeights hK (x := ⟨x.1, space_awayFrom_subset x.2⟩) hG.1 hxG
  obtain ⟨v, hvF, hvG⟩ := Finset.not_subset.1 hG.2
  change pointOfWeights hK (retractWeights (K.nonempty_of_mem_faces hF)
    (baryCoord hK ⟨x.1, space_awayFrom_subset x.2⟩)) = x
  rw [retractWeights_eq_self _ hw.1 hvF (hw.2.1 v hvG)]
  exact pointOfWeights_baryCoord hK _

/-- For a face `F` of `K`, `x ∈ K.space \ {F.centroid ℝ id}` and `0 ≤ s ≤ 1`, the point
`(1 - s) • awayFromRetraction hK hF x + s • x` lies in `K.space \ {F.centroid ℝ id}`. -/
theorem awayFromHomotopy_mem (hK : K.faces.Finite) (hF : F ∈ K.faces)
    (x : ↥(K.space \ {F.centroid ℝ id})) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) • (awayFromRetraction hK hF x : E) + s • (x : E) ∈ K.space \ {F.centroid ℝ id} := by
  have hne := K.nonempty_of_mem_faces hF
  have hx := baryCoord_ne_centroidWeightsIndicator hK hF (x := ⟨x.1, x.2.1⟩) x.2.2
  obtain ⟨G, hG, hw⟩ := mem_weights.1 (baryCoord_mem_weights hK ⟨x.1, x.2.1⟩)
  have hr := retractWeights_mem_simplexWeights hne hw (faceDepth_lt_one hne hw hx)
  have hc : (1 - s) • retractWeights hne (baryCoord hK ⟨x.1, x.2.1⟩) +
      s • baryCoord hK ⟨x.1, x.2.1⟩ ∈ simplexWeights G :=
    convex_simplexWeights G hr hw (sub_nonneg.2 hs1) hs0 (by ring)
  have hval : (1 - s) • (awayFromRetraction hK hF x : E) + s • (x : E) =
      pointOfWeights hK ((1 - s) • retractWeights hne (baryCoord hK ⟨x.1, x.2.1⟩) +
        s • baryCoord hK ⟨x.1, x.2.1⟩) := by
    rw [pointOfWeights_add_smul, pointOfWeights_baryCoord, coe_awayFromRetraction_apply]
  rw [hval]
  refine ⟨pointOfWeights_mem_space hK (mem_weights.2 ⟨G, hG, hc⟩), fun h => ?_⟩
  refine homotopyWeights_ne hne hw (faceDepth_lt_one hne hw hx) hs1 ?_
  have hμ := centroidWeightsIndicator_mem_simplexWeights hne
  refine injOn_pointOfWeights hK (mem_weights.2 ⟨G, hG, hc⟩) (mem_weights.2 ⟨F, hF, hμ⟩) ?_
  rw [Set.mem_singleton_iff.1 h, pointOfWeights_eq hK hF hμ, sum_centroidWeightsIndicator_smul hne]

/-- **Straight-line deformation.** For a face `F` of a complex `K` with finitely many faces, the
homotopy `(s, x) ↦ (1 - s) • awayFromRetraction hK hF x + s • x` in
`K.space \ {F.centroid ℝ id}` from `awayFromInclusion hF ∘ awayFromRetraction hK hF` to the
identity, relative to `(K.awayFrom F).space` (the range of `awayFromInclusion hF`), on which it
is constant. -/
noncomputable def awayFromHomotopy (hK : K.faces.Finite) (hF : F ∈ K.faces) :
    ContinuousMap.HomotopyRel ((awayFromInclusion hF).comp (awayFromRetraction hK hF))
      (ContinuousMap.id _) (Set.range (awayFromInclusion hF)) where
  toFun z := ⟨(1 - (z.1 : ℝ)) • (awayFromRetraction hK hF z.2 : E) + (z.1 : ℝ) • (z.2 : E),
    awayFromHomotopy_mem hK hF z.2 z.1.2.1 z.1.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun z : unitInterval × ↥(K.space \ {F.centroid ℝ id}) => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun z : unitInterval × ↥(K.space \ {F.centroid ℝ id}) =>
        (awayFromRetraction hK hF z.2 : E) :=
      continuous_subtype_val.comp ((awayFromRetraction hK hF).continuous.comp continuous_snd)
    have h3 : Continuous fun z : unitInterval × ↥(K.space \ {F.centroid ℝ id}) => (z.2 : E) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)
  map_zero_left x := by
    ext
    simp [coe_awayFromInclusion_apply]
  map_one_left x := by
    ext
    simp
  prop' t := by
    rintro x ⟨y, rfl⟩
    have h := congrArg (fun f => (f y : E)) (awayFromRetraction_comp_awayFromInclusion hK hF)
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at h
    ext
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, coe_awayFromInclusion_apply, h]
    rw [← add_smul, sub_add_cancel, one_smul]

/-- **Star deformation.** Let `K` be a geometric simplicial complex with finitely many faces in
a Hausdorff topological vector space over `ℝ`, and let `F` be a face of `K` with barycenter
`F.centroid ℝ id`. Then `K.space \ {F.centroid ℝ id}` is homotopy equivalent to
`(K.awayFrom F).space`, the underlying space of the subcomplex of faces not containing `F`. The
forward map is `awayFromRetraction hK hF` and the inverse map is the inclusion
`awayFromInclusion hF`. -/
noncomputable def awayFromHomotopyEquiv (hK : K.faces.Finite) (hF : F ∈ K.faces) :
    ContinuousMap.HomotopyEquiv ↥(K.space \ {F.centroid ℝ id}) ↥(K.awayFrom F).space where
  toFun := awayFromRetraction hK hF
  invFun := awayFromInclusion hF
  left_inv := ⟨(awayFromHomotopy hK hF).toHomotopy⟩
  right_inv := by
    rw [awayFromRetraction_comp_awayFromInclusion]

end Geometry.SimplicialComplex
