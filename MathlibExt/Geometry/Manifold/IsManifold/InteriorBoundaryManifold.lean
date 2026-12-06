/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The interior and the boundary of a manifold with boundary are manifolds

Let `M` be a `C¹` manifold modelled on `I : ModelWithCorners 𝕜 E H`. Its interior
`I.interior M` is an open subset of `M`, and each chart of `M`, followed by the model `I` and
restricted to the interior, is an open partial homeomorphism from `I.interior M` onto an open
subset of `E` contained in `interior (range I)`. These charts make `I.interior M` a charted
space modelled on `E`; if `M` is moreover a `Cⁿ` manifold (for any `n`, `0` included), they are
`Cⁿ`-compatible, so `I.interior M` is a `Cⁿ` manifold modelled on `𝓘(𝕜, E)`, that is, a
manifold without boundary. For the model
`𝓡∂ n` of manifolds with boundary this is a manifold modelled on `𝓡 n`.

For `M` modelled on the half-space model `𝓡∂ (m + 1)`, whose boundary hyperplane is
`{x | x 0 = 0}`, a chart of `M` maps boundary points of `M` exactly to points of that
hyperplane. Forgetting the vanishing first coordinate turns such a chart, restricted to the
boundary `(𝓡∂ (m + 1)).boundary M`, into an open partial homeomorphism onto an open subset of
`EuclideanSpace ℝ (Fin m)`, for `M` a `C¹` manifold. These charts make the boundary a `Cⁿ`
manifold modelled on `𝓡 m` whenever `M` is moreover a `Cⁿ` manifold (for any `n`, `0`
included).

Hausdorffness and second countability of both subspaces are inherited from `M` through the
subtype instances.

## Main declarations

* `ModelWithCorners.interiorOpenPartialHomeomorph I`: the model `I` as an open partial
  homeomorphism from `I ⁻¹' interior (range I)` onto `interior (range I)`.
* `ModelWithCorners.isInteriorPoint_iff_extChartAt_mem_interior_range`: in a `C¹` manifold, a
  point of the source of the chart at `x` is an interior point if and only if the extended
  chart at `x` sends it to `interior (range I)`.
* `ModelWithCorners.interiorChartAt`, `ModelWithCorners.instChartedSpaceInterior`,
  `ModelWithCorners.instIsManifoldInterior`: the charts of the interior and the resulting
  manifold structure without boundary.
* `EuclideanHalfSpace.boundaryCoords`, `EuclideanHalfSpace.ofBoundaryCoords`: forgetting and
  inserting the first coordinate.
* `EuclideanHalfSpace.boundaryChartAt`, `EuclideanHalfSpace.instChartedSpaceBoundary`,
  `EuclideanHalfSpace.instIsManifoldBoundary`: the charts of the boundary and the resulting
  manifold structure.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., the `C¹` case of Proposition 1.38(a),
  (b).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Function
open scoped Topology Manifold ContDiff

noncomputable section

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The model with corners `I : ModelWithCorners 𝕜 E H`, viewed as an open partial
homeomorphism from the open set `I ⁻¹' interior (range I)` of `H` onto the open set
`interior (range I)` of `E`, with inverse `I.symm`. -/
def interiorOpenPartialHomeomorph : OpenPartialHomeomorph H E where
  toFun := I
  invFun := I.symm
  source := I ⁻¹' interior (range I)
  target := interior (range I)
  map_source' _ h := h
  map_target' z hz := by
    change I (I.symm z) ∈ interior (range I)
    rwa [I.right_inv (interior_subset hz)]
  left_inv' y _ := I.left_inv y
  right_inv' _ hz := I.right_inv (interior_subset hz)
  open_source := isOpen_interior.preimage I.continuous
  open_target := isOpen_interior
  continuousOn_toFun := I.continuous.continuousOn
  continuousOn_invFun := I.continuous_symm.continuousOn

/-- As a function, `I.interiorOpenPartialHomeomorph` is the model `I` itself. -/
@[simp]
theorem interiorOpenPartialHomeomorph_coe : ⇑(I.interiorOpenPartialHomeomorph) = I :=
  rfl

/-- In a `Cⁿ` manifold with `n ≠ 0`, a point `y` in the source of the chart at `x` is an
interior point if and only if the extended chart at `x` sends it to `interior (range I)`. -/
theorem isInteriorPoint_iff_extChartAt_mem_interior_range {n : ℕ∞ω} [IsManifold I n M]
    (hn : n ≠ 0) {x y : M} (hy : y ∈ (chartAt H x).source) :
    I.IsInteriorPoint y ↔ extChartAt I x y ∈ interior (range I) := by
  rw [I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x) hy]
  exact ⟨fun h ↦ interior_mono (OpenPartialHomeomorph.extend_target_subset_range _) h,
    fun h ↦ (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hy) h⟩

section Interior

variable [IsManifold I 1 M]

variable (I) in
/-- The chart of the interior `I.interior M` of a `C¹` manifold at an interior point `x`: the
chart of `M` at `x` followed by the model `I`, restricted to interior points. It is defined on
the interior points in the source of the chart of `M` at `x`, takes values in
`interior (range I)`, and agrees with the extended chart `extChartAt I x`. -/
def interiorChartAt (x : I.interior M) : OpenPartialHomeomorph (I.interior M) E :=
  haveI : Nonempty (I.interior M) := ⟨x⟩
  ((I.isOpen_interior one_ne_zero).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    Subtype.val).trans ((chartAt H (x : M)).trans I.interiorOpenPartialHomeomorph)

/-- The chart of the interior at `x` sends an interior point `y` to `extChartAt I x y`. -/
@[simp]
theorem interiorChartAt_apply (x y : I.interior M) :
    interiorChartAt I x y = extChartAt I (x : M) y :=
  rfl

/-- The source of the chart of the interior at `x` consists of the interior points in the
source of the chart of `M` at `x`. -/
theorem interiorChartAt_source (x : I.interior M) :
    (interiorChartAt I x).source = Subtype.val ⁻¹' (chartAt H (x : M)).source := by
  ext y
  simp only [interiorChartAt, OpenPartialHomeomorph.trans_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_inter_iff, mem_univ,
    mem_preimage, true_and, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  exact ⟨And.left, fun hy ↦
    ⟨hy, (I.isInteriorPoint_iff_extChartAt_mem_interior_range one_ne_zero hy).mp y.2⟩⟩

/-- The target of the chart of the interior at `x` is the part of the target of the extended
chart `extChartAt I x` lying in `interior (range I)`. -/
theorem interiorChartAt_target (x : I.interior M) :
    (interiorChartAt I x).target = (extChartAt I (x : M)).target ∩ interior (range I) := by
  ext z
  simp only [interiorChartAt, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe_subtype,
    extChartAt_target]
  change (z ∈ interior (range I) ∧ I.symm z ∈ (chartAt H (x : M)).target) ∧
      I.IsInteriorPoint ((chartAt H (x : M)).symm (I.symm z)) ↔
    (I.symm z ∈ (chartAt H (x : M)).target ∧ z ∈ range I) ∧ z ∈ interior (range I)
  constructor
  · rintro ⟨⟨hz, hzt⟩, -⟩
    exact ⟨⟨hzt, interior_subset hz⟩, hz⟩
  · rintro ⟨⟨hzt, -⟩, hz⟩
    refine ⟨⟨hz, hzt⟩, ?_⟩
    rw [I.isInteriorPoint_iff_extChartAt_mem_interior_range one_ne_zero
      ((chartAt H (x : M)).map_target hzt)]
    rwa [extChartAt_coe, comp_apply, (chartAt H (x : M)).right_inv hzt,
      I.right_inv (interior_subset hz)]

/-- On its target, the inverse of the chart of the interior at `x` is the inverse of the
extended chart `extChartAt I x`. -/
theorem coe_interiorChartAt_symm {x : I.interior M} {z : E}
    (hz : z ∈ (interiorChartAt I x).target) :
    ((interiorChartAt I x).symm z : M) = (extChartAt I (x : M)).symm z := by
  have hy := (interiorChartAt I x).map_target hz
  rw [interiorChartAt_source] at hy
  have h : extChartAt I (x : M) ((interiorChartAt I x).symm z) = z :=
    (interiorChartAt I x).right_inv hz
  conv_rhs => rw [← h]
  rw [(extChartAt I (x : M)).left_inv (by rwa [extChartAt_source])]

/-- The interior `I.interior M` of a `C¹` manifold `M` modelled on `I : ModelWithCorners 𝕜 E H`
is a charted space modelled on `E`, with the charts `ModelWithCorners.interiorChartAt`. -/
instance instChartedSpaceInterior : ChartedSpace E (I.interior M) where
  atlas := range (interiorChartAt I)
  chartAt := interiorChartAt I
  mem_chart_source x := by
    rw [interiorChartAt_source]
    exact mem_chart_source H (x : M)
  chart_mem_atlas x := mem_range_self x

/-- The preferred chart of the interior at `x` is `ModelWithCorners.interiorChartAt I x`. -/
theorem chartAt_interior (x : I.interior M) : chartAt E x = interiorChartAt I x :=
  rfl

omit [IsManifold I 1 M] in
/-- Let `M` be a `Cⁿ` manifold modelled on `I`, let `E'` be a normed `𝕜`-vector space, and let
`S` be a charted space over `E'` whose atlas is `range φ` for a family of charts `φ` indexed by
`S`. Let `val : S → M` be a function, and let `f : E → E'` and `g : E' → E` be `Cⁿ` maps.
If, for every `x : S`, `val` maps the source of `φ x` into the source of `chartAt H (val x)`, with
`φ x y = f (extChartAt I (val x) (val y))` on that source, and `g` maps the target of `φ x` into
the target of `extChartAt I (val x)`, with `val ((φ x).symm z) = (extChartAt I (val x)).symm (g z)`
on that target, then `S` is a `Cⁿ` manifold modelled on `𝓘(𝕜, E')`. -/
private theorem isManifold_of_extChartAt {n : ℕ∞ω} [IsManifold I n M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {S : Type*} [TopologicalSpace S] [ChartedSpace E' S]
    (φ : S → OpenPartialHomeomorph S E') (hatlas : atlas E' S = range φ)
    (val : S → M) {f : E → E'} {g : E' → E} (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g)
    (hsource : ∀ x, MapsTo val (φ x).source (chartAt H (val x)).source)
    (happly : ∀ x, ∀ y ∈ (φ x).source, φ x y = f (extChartAt I (val x) (val y)))
    (htarget : ∀ x, MapsTo g (φ x).target (extChartAt I (val x)).target)
    (hsymm : ∀ x, ∀ z ∈ (φ x).target, val ((φ x).symm z) = (extChartAt I (val x)).symm (g z)) :
    IsManifold 𝓘(𝕜, E') n S := by
  apply isManifold_of_contDiffOn
  rw [hatlas]
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, id_comp, comp_id]
  have hmaps : MapsTo g ((φ x).symm ≫ₕ φ x').source
      (I.extendCoordChange (chartAt H (val x)) (chartAt H (val x'))).source := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    obtain ⟨hzt, hzs⟩ := hz
    exact ⟨htarget x hzt, by simpa [extChartAt_source, hsymm x z hzt] using hsource x' hzs⟩
  refine (hf.contDiffOn.comp ((contDiffOn_ext_coord_change (I := I) (n := n) (val x') (val x)).comp
    hg.contDiffOn hmaps) (mapsTo_univ _ _)).congr ?_
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  rw [OpenPartialHomeomorph.coe_trans, comp_apply, happly x' _ hz.2, hsymm x z hz.1]
  rfl

/-- The interior `I.interior M` of a `C¹` manifold `M` modelled on `I : ModelWithCorners 𝕜 E H`
that is also `Cⁿ` (for any `n`, `0` included) is a `Cⁿ` manifold without boundary modelled on
`𝓘(𝕜, E)`. -/
instance instIsManifoldInterior {n : ℕ∞ω} [IsManifold I n M] :
    IsManifold 𝓘(𝕜, E) n (I.interior M) :=
  isManifold_of_extChartAt (I := I) (interiorChartAt I) rfl Subtype.val contDiff_id contDiff_id
    (fun x ↦ (interiorChartAt_source x).subset) (fun x y _ ↦ interiorChartAt_apply x y)
    (fun x z hz ↦ by rw [interiorChartAt_target] at hz; exact hz.1)
    (fun _ _ ↦ coe_interiorChartAt_symm)

end Interior

end ModelWithCorners

namespace EuclideanHalfSpace

variable {m : ℕ}

/-- The last `m` coordinates of a point of `EuclideanSpace ℝ (Fin (m + 1))`, forgetting the
first one: `(x₀, x₁, …, xₘ) ↦ (x₁, …, xₘ)`. -/
def boundaryCoords (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ x i.succ

/-- The point of `EuclideanSpace ℝ (Fin (m + 1))` with first coordinate `0` and remaining
coordinates `y`: `(y₁, …, yₘ) ↦ (0, y₁, …, yₘ)`. -/
def ofBoundaryCoords (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 y.ofLp)

/-- The `i`-th coordinate of `boundaryCoords x` is the `(i + 1)`-th coordinate of `x`. -/
@[simp]
theorem boundaryCoords_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    boundaryCoords x i = x i.succ :=
  rfl

/-- The first coordinate of `ofBoundaryCoords y` is `0`. -/
@[simp]
theorem ofBoundaryCoords_apply_zero (y : EuclideanSpace ℝ (Fin m)) : ofBoundaryCoords y 0 = 0 :=
  rfl

/-- The `(i + 1)`-th coordinate of `ofBoundaryCoords y` is the `i`-th coordinate of `y`. -/
@[simp]
theorem ofBoundaryCoords_apply_succ (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ofBoundaryCoords y i.succ = y i :=
  rfl

/-- Forgetting the first coordinate of `(0, y)` gives back `y`. -/
@[simp]
theorem boundaryCoords_ofBoundaryCoords (y : EuclideanSpace ℝ (Fin m)) :
    boundaryCoords (ofBoundaryCoords y) = y :=
  rfl

/-- A point of `EuclideanSpace ℝ (Fin (m + 1))` with vanishing first coordinate is recovered from
its last `m` coordinates. -/
theorem ofBoundaryCoords_boundaryCoords {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x 0 = 0) :
    ofBoundaryCoords (boundaryCoords x) = x := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [hx]
  · simp

/-- Points with vanishing first coordinate lie in the closed half-space `range (𝓡∂ (m + 1))`. -/
theorem ofBoundaryCoords_mem_range (y : EuclideanSpace ℝ (Fin m)) :
    ofBoundaryCoords y ∈ range (𝓡∂ (m + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp

/-- Forgetting the first coordinate is a smooth (indeed analytic) map. -/
theorem contDiff_boundaryCoords {n : ℕ∞ω} :
    ContDiff ℝ n (boundaryCoords (m := m)) := by
  rw [contDiff_euclidean]
  intro i
  exact contDiff_piLp_apply (p := 2) (i := i.succ)

/-- Inserting `0` as first coordinate is a smooth (indeed analytic) map. -/
theorem contDiff_ofBoundaryCoords {n : ℕ∞ω} :
    ContDiff ℝ n (ofBoundaryCoords (m := m)) := by
  rw [contDiff_euclidean]
  intro i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simpa using contDiff_const (c := (0 : ℝ))
  · simpa using contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := n) (i := i)

/-- Forgetting the first coordinate is continuous. -/
theorem continuous_boundaryCoords : Continuous (boundaryCoords (m := m)) :=
  contDiff_boundaryCoords.continuous (n := 0)

/-- Inserting `0` as first coordinate is continuous. -/
theorem continuous_ofBoundaryCoords : Continuous (ofBoundaryCoords (m := m)) :=
  contDiff_ofBoundaryCoords.continuous (n := 0)

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M]

/-- In a `C¹` manifold modelled on `𝓡∂ n`, the chart at `x` sends a boundary point of its
source to a point of the half-space with first coordinate `0`. -/
theorem extChartAt_apply_zero_of_isBoundaryPoint {x y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace n) x).source) (hb : (𝓡∂ n).IsBoundaryPoint y) :
    extChartAt (𝓡∂ n) x y 0 = 0 := by
  have hnn : 0 ≤ extChartAt (𝓡∂ n) x y 0 := (chartAt (EuclideanHalfSpace n) x y).2
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) hnn
  have hint : (𝓡∂ n).IsInteriorPoint y := by
    rw [(𝓡∂ n).isInteriorPoint_iff_extChartAt_mem_interior_range one_ne_zero hy,
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpos
  exact ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint y).mp hint hb

/-- In a `C¹` manifold modelled on `𝓡∂ n`, the inverse of the extended chart at `x` sends a
point of its target with first coordinate `0` to a boundary point. -/
theorem isBoundaryPoint_extChartAt_symm {x : M} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡∂ n) x).target) (hz0 : z 0 = 0) :
    (𝓡∂ n).IsBoundaryPoint ((extChartAt (𝓡∂ n) x).symm z) := by
  have hs : (extChartAt (𝓡∂ n) x).symm z ∈ (chartAt (EuclideanHalfSpace n) x).source := by
    simpa [extChartAt_source] using (extChartAt (𝓡∂ n) x).map_target hz
  rw [(𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint,
    (𝓡∂ n).isInteriorPoint_iff_extChartAt_mem_interior_range one_ne_zero hs,
    (extChartAt (𝓡∂ n) x).right_inv hz, interior_range_modelWithCornersEuclideanHalfSpace]
  simp [hz0]

-- The dimension of the half-space model is written `Nat.succ m` rather than `m + 1` in this
-- section: with `m + 1`, instance search and the lemmas below fail for manifolds whose structure
-- is declared at dimension `1`, such as `Set.Icc 0 1`.
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (Nat.succ m)) M]
  [IsManifold (𝓡∂ (Nat.succ m)) 1 M]

open scoped Classical in
/-- The chart of the boundary `(𝓡∂ (m + 1)).boundary M` of a `C¹` manifold at a boundary point
`x`: the extended chart of `M` at `x`, restricted to boundary points, followed by forgetting the
(vanishing) first coordinate. Its source consists of the boundary points in the source of the
chart of `M` at `x`, its target of those `y` for which `(0, y)` lies in the target of the
extended chart at `x`, and its inverse sends such `y` to the inverse image of `(0, y)` under
the extended chart (outside the target, it returns `x`). -/
def boundaryChartAt (x : (𝓡∂ (Nat.succ m)).boundary M) :
    OpenPartialHomeomorph ((𝓡∂ (Nat.succ m)).boundary M) (EuclideanSpace ℝ (Fin m)) where
  toFun y := boundaryCoords (extChartAt (𝓡∂ (Nat.succ m)) (x : M) y)
  invFun z :=
    if h : ofBoundaryCoords z ∈ (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).target then
      ⟨(extChartAt (𝓡∂ (Nat.succ m)) (x : M)).symm (ofBoundaryCoords z),
        isBoundaryPoint_extChartAt_symm h (ofBoundaryCoords_apply_zero z)⟩
    else x
  source := Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace (Nat.succ m)) (x : M)).source
  target := ofBoundaryCoords ⁻¹' (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).target
  map_source' y hy := by
    rw [mem_preimage, ofBoundaryCoords_boundaryCoords
      (extChartAt_apply_zero_of_isBoundaryPoint hy y.2)]
    exact (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).map_source (by simpa [extChartAt_source] using hy)
  map_target' z hz := by
    rw [mem_preimage] at hz
    rw [dite_eq_left hz, mem_preimage]
    simpa [extChartAt_source] using (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).map_target hz
  left_inv' y hy := by
    have hy' : (y : M) ∈ (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).source := by
      simpa [extChartAt_source] using hy
    have h0 := ofBoundaryCoords_boundaryCoords (extChartAt_apply_zero_of_isBoundaryPoint hy y.2)
    have hmem : ofBoundaryCoords (boundaryCoords (extChartAt (𝓡∂ (Nat.succ m)) (x : M) y)) ∈
        (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).target := by
      rw [h0]
      exact (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).map_source hy'
    simp only [hmem, ↓reduceDIte]
    exact Subtype.ext (by simp only [h0]; exact (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).left_inv hy')
  right_inv' z hz := by
    rw [mem_preimage] at hz
    simp only [hz, ↓reduceDIte, (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).right_inv hz,
      boundaryCoords_ofBoundaryCoords]
  open_source :=
    (chartAt (EuclideanHalfSpace (Nat.succ m)) (x : M)).open_source.preimage continuous_subtype_val
  open_target := by
    have h : ofBoundaryCoords ⁻¹' (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).target =
        ((𝓡∂ (Nat.succ m)).symm ∘ ofBoundaryCoords) ⁻¹'
          (chartAt (EuclideanHalfSpace (Nat.succ m)) (x : M)).target := by
      ext z
      simp only [mem_preimage, extChartAt_target, mem_inter_iff, comp_apply,
        ofBoundaryCoords_mem_range, and_true]
    rw [h]
    exact (chartAt (EuclideanHalfSpace (Nat.succ m)) (x : M)).open_target.preimage
      ((𝓡∂ (Nat.succ m)).continuous_symm.comp continuous_ofBoundaryCoords)
  continuousOn_toFun := by
    refine continuous_boundaryCoords.comp_continuousOn ?_
    refine (continuousOn_extChartAt (I := 𝓡∂ (Nat.succ m)) (x : M)).comp
      continuous_subtype_val.continuousOn fun y hy ↦ ?_
    simpa [extChartAt_source] using hy
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).symm ∘ ofBoundaryCoords)
      ?_ fun z hz ↦ ?_
    · exact (continuousOn_extChartAt_symm (x : M)).comp continuous_ofBoundaryCoords.continuousOn
        fun z hz ↦ hz
    · rw [mem_preimage] at hz
      simp only [comp_apply, dite_eq_left hz]

/-- The chart of the boundary at `x` sends a boundary point `y` to the last `m` coordinates of
`extChartAt (𝓡∂ (m + 1)) x y`. -/
@[simp]
theorem boundaryChartAt_apply (x y : (𝓡∂ (Nat.succ m)).boundary M) :
    boundaryChartAt x y = boundaryCoords (extChartAt (𝓡∂ (Nat.succ m)) (x : M) y) :=
  rfl

/-- The source of the chart of the boundary at `x` consists of the boundary points in the source
of the chart of `M` at `x`. -/
theorem boundaryChartAt_source (x : (𝓡∂ (Nat.succ m)).boundary M) :
    (boundaryChartAt x).source =
      Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace (Nat.succ m)) (x : M)).source :=
  rfl

/-- The target of the chart of the boundary at `x` consists of the `y` such that `(0, y)` lies
in the target of the extended chart at `x`. -/
theorem boundaryChartAt_target (x : (𝓡∂ (Nat.succ m)).boundary M) :
    (boundaryChartAt x).target =
      ofBoundaryCoords ⁻¹' (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).target :=
  rfl

/-- On its target, the inverse of the chart of the boundary at `x` sends `y` to the inverse
image of `(0, y)` under the extended chart at `x`. -/
theorem coe_boundaryChartAt_symm {x : (𝓡∂ (Nat.succ m)).boundary M} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ (boundaryChartAt x).target) :
    ((boundaryChartAt x).symm y : M) =
      (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).symm (ofBoundaryCoords y) := by
  have hy' : ofBoundaryCoords y ∈ (extChartAt (𝓡∂ (Nat.succ m)) (x : M)).target := hy
  rw [show (boundaryChartAt x).symm y =
      ⟨_, isBoundaryPoint_extChartAt_symm hy' (ofBoundaryCoords_apply_zero y)⟩ from
    dite_eq_left hy']

/-- The boundary `(𝓡∂ (m + 1)).boundary M` of a `C¹` manifold `M` modelled on `𝓡∂ (m + 1)` is a
charted space modelled on `EuclideanSpace ℝ (Fin m)`, with the charts
`EuclideanHalfSpace.boundaryChartAt`. -/
instance instChartedSpaceBoundary :
    ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (Nat.succ m)).boundary M) where
  atlas := range boundaryChartAt
  chartAt := boundaryChartAt
  mem_chart_source x := mem_chart_source (EuclideanHalfSpace (Nat.succ m)) (x : M)
  chart_mem_atlas x := mem_range_self x

/-- The preferred chart of the boundary at `x` is `EuclideanHalfSpace.boundaryChartAt x`. -/
theorem chartAt_boundary (x : (𝓡∂ (Nat.succ m)).boundary M) :
    chartAt (EuclideanSpace ℝ (Fin m)) x = boundaryChartAt x :=
  rfl

/-- The boundary `(𝓡∂ (m + 1)).boundary M` of a `C¹` manifold `M` modelled on `𝓡∂ (m + 1)` that
is also `Cⁿ` (for any `n`, `0` included) is a `Cⁿ` manifold modelled on `𝓡 m`, a manifold
without boundary. -/
instance instIsManifoldBoundary {n : ℕ∞ω} [IsManifold (𝓡∂ (Nat.succ m)) n M] :
    IsManifold (𝓡 m) n ((𝓡∂ (Nat.succ m)).boundary M) :=
  ModelWithCorners.isManifold_of_extChartAt (I := 𝓡∂ (Nat.succ m)) boundaryChartAt rfl
    Subtype.val contDiff_boundaryCoords contDiff_ofBoundaryCoords
    (fun x ↦ (boundaryChartAt_source x).subset) (fun x y _ ↦ boundaryChartAt_apply x y)
    (fun x ↦ (boundaryChartAt_target x).subset)
    (fun _ _ ↦ coe_boundaryChartAt_symm)

end EuclideanHalfSpace
