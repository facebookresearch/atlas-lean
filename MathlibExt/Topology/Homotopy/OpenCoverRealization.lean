/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Realization of an open cover

Finite intersections times their closed simplices are pasted along faces. The topology
is the quotient topology of this pasting, not an assumed product-subspace topology.
A subordinate partition picks one point continuously in every fiber. The deformation to
that section preserves the base coordinate and fixes the section throughout.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition (PDF dated 26 October 2022),
  Proposition 4G.2 and proof, p. 459. Page numbers here are those of that edition.
-/

public noncomputable section
open Set Topology Filter Convexity ContinuousMap Function
open scoped unitInterval
universe u v
namespace Topology

/-- **The realization of the finite intersections of a cover.**
For an indexed family of subsets of a topological space, a point consists of a base point $x$ and
nonnegative, finitely supported weights summing to one on indices whose sets
contain $x$. The topology is final for the maps from each finite intersection times its
closed simplex: a zero weight allows the corresponding index to be omitted.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, for an open cover of a
paracompact space.
The same construction is used here for any indexed family of subsets. -/
@[ext] structure CoverRealization {ι : Type u} {X : Type v} (U : ι → Set X) where
  base : X
  coords : StdSimplex ℝ ι
  mem_of_ne : ∀ i, coords.weights i ≠ 0 → base ∈ U i

namespace CoverRealization
variable {ι : Type u} {X : Type v} (U : ι → Set X)

/-- **The chart before its faces are identified.** For a finite index set $k$, take
the product of the intersection of the sets indexed by $k$ and the ordinary closed
simplex with vertex set $k$. If the sets have no common point, the chart is empty.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, for an open cover of a
paracompact space.
The same charts are used here for any indexed family of subsets. -/
abbrev Piece (k : Finset ι) := {x : X // ∀ i ∈ k, x ∈ U i} × StdSimplex ℝ k

/-- **A simplex chart of the cover realization.** From the intersection indexed by a
finite set $k$ times the simplex on $k$, keep the base point and extend its weights by
zero outside $k$. Different charts represent the same point precisely when the base
points and the extended weights agree.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, for an open cover of a
paracompact space.
The same chart maps are used here for any indexed family of subsets. -/
def piece (k : Finset ι) (z : Piece U k) : CoverRealization U where
  base := z.1.val
  coords := z.2.map Subtype.val
  mem_of_ne i hi := by
    apply z.1.2 i; by_contra hn
    exact hi (Finsupp.mapDomain_of_notMem_range z.2.weights i (by simpa using hn))

/-- **The quotient map attaching all finite-intersection simplices.** Take the disjoint
union of the finite intersections, each crossed with the simplex on its index set.
The map sends a point of the chart indexed by $k$ to its image under that chart map.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, for an open cover of a
paracompact space.
The attaching map here is defined for any indexed family of subsets. -/
def attach (z : Σ k, Piece U k) := piece U z.1 z.2

private theorem exists_face (w : StdSimplex ℝ ι) (k : Finset ι)
    (hw : ∀ i, i ∉ k → w.weights i = 0) : ∃ v : StdSimplex ℝ k, v.map Subtype.val = w := by
  apply (StdSimplex.mem_range_map_iff ..).mpr; intro i hi; apply hw i; simpa using hi

variable [TopologicalSpace X]
instance instTopologicalSpace : TopologicalSpace (CoverRealization U) :=
  TopologicalSpace.coinduced (attach U) inferInstance

/-- **Pasting finite cover charts gives the quotient topology.** The attaching map
from the disjoint union of the charts is surjective and a quotient map.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, for an open cover of a
paracompact space.
The quotient description here holds for any indexed family of subsets. -/
theorem isQuotientMap_attach : IsQuotientMap (attach U) := by
  refine ⟨⟨rfl⟩, fun z ↦ ?_⟩
  let k := z.coords.weights.support
  obtain ⟨v, hv⟩ := exists_face z.coords k (fun i hi ↦ Finsupp.notMem_support_iff.mp hi)
  exact ⟨⟨k, ⟨⟨z.base, fun i hi ↦ z.mem_of_ne i (Finsupp.mem_support_iff.mp hi)⟩, v⟩⟩,
    CoverRealization.ext rfl hv⟩

@[fun_prop] theorem continuous_piece (k : Finset ι) : Continuous (piece U k) :=
  (isQuotientMap_attach U).continuous.comp (continuous_sigmaMk (i := k))

/-- **Testing continuity out of a cover realization.** A function on the realization
is continuous if and only if it is continuous on every finite intersection times its
closed simplex. There is no local finiteness hypothesis on the family of sets.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, for an open cover of a
paracompact space.
The continuity criterion here holds for any indexed family of subsets. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (f : CoverRealization U → Y) :
    Continuous f ↔ ∀ k : Finset ι, Continuous (f ∘ piece U k) := by
  rw [(isQuotientMap_attach U).continuous_iff]; exact continuous_sigma_iff

/-- **Projection of the cover realization onto the covered space.** The projection forgets
the barycentric weights and retains the common point in the intersection. It is continuous.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), Proposition 4G.2, p. 459, for an
open cover. The projection here is defined for any indexed family of subsets. -/
@[expose] def proj : C(CoverRealization U, X) :=
  ⟨base, by
    apply (continuous_iff U _).mpr; intro k
    exact continuous_subtype_val.comp (continuous_fst (X := {x : X // ∀ i ∈ k, x ∈ U i}))⟩

/-- **The projection of a cover realization has the union as its range.** For any indexed
family of subsets of a topological space, the range of the projection from the realization
to the space is the union of the family, even when that union is not the whole space.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), Proposition 4G.2, p. 459, for an
open cover. The range formula for a general family is derived here. -/
theorem range_proj : range (proj U) = ⋃ i, U i := by
  ext x; constructor
  · rintro ⟨z, rfl⟩; obtain ⟨i, hi⟩ := z.coords.support_weights_nonempty
    exact mem_iUnion.mpr ⟨i, z.mem_of_ne i (Finsupp.mem_support_iff.mp hi)⟩
  · intro hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨⟨x, .single i, ?_⟩, rfl⟩; intro j hj
    have : j = i := by by_contra ne; simp [StdSimplex.single, Ne.symm ne] at hj
    simpa [this] using hi

/-- **Forgetting the base point is continuous into the weak simplex.** Mapping a point
of the cover realization to its weights gives a continuous map into the full standard
simplex on the covering indices, with the final topology of its finite faces.

Source: This projection is derived here from the simplex charts in A. Hatcher,
*Algebraic Topology*, author's online edition (PDF dated 26 October 2022),
proof of Proposition 4G.2, p. 459. -/
theorem continuous_coords : Continuous (coords : CoverRealization U → StdSimplex ℝ ι) :=
  (continuous_iff U _).mpr fun _ ↦ (StdSimplex.continuous_map ℝ Subtype.val).comp continuous_snd

-- On a neighborhood selected by the partition we must factor into a single finite
-- chart. Coordinatewise continuity suffices there because that simplex is finite.
private theorem continuous_factor {Y : Type*} [TopologicalSpace Y] (f : Y → CoverRealization U)
    (k : Finset ι) (hb : Continuous (fun y ↦ (f y).base))
    (hm : ∀ y i, i ∈ k → (f y).base ∈ U i)
    (hs : ∀ y i, i ∉ k → (f y).coords.weights i = 0)
    (hw : ∀ i : ι, Continuous (fun y ↦ (f y).coords.weights i)) : Continuous f := by
  choose w eq using fun y ↦ exists_face (f y).coords k (hs y)
  have cw : Continuous w := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ k).continuous_iff.mpr
    apply continuous_pi; intro i
    have e (y : Y) : (w y).weights i = (f y).coords.weights i := by
      rw [← eq y, StdSimplex.weights_map,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    simpa only [Function.comp_apply, e] using hw i
  let g : Y → Piece U k := fun y ↦ (⟨(f y).base, hm y⟩, w y)
  have cg : Continuous g := (hb.subtype_mk _).prodMk cw
  have eg (y) : piece U k (g y) = f y := CoverRealization.ext rfl (eq y)
  exact ((continuous_piece U k).comp cg).congr eg

private theorem continuous_local {Y : Type*} [TopologicalSpace Y] (f : Y → CoverRealization U)
    (hb : Continuous (fun y ↦ (f y).base))
    (hw : ∀ i : ι, Continuous (fun y ↦ (f y).coords.weights i))
    (hl : ∀ y : Y, ∃ k : Finset ι, ∀ᶠ z in 𝓝 y,
      (∀ i ∈ k, (f z).base ∈ U i) ∧ ∀ i, i ∉ k → (f z).coords.weights i = 0) : Continuous f := by
  apply continuous_iff_continuousAt.mpr; intro y
  obtain ⟨k, hk⟩ := hl y
  let V := {z : Y | (∀ i ∈ k, (f z).base ∈ U i) ∧ ∀ i, i ∉ k → (f z).coords.weights i = 0}
  have hv : V ∈ 𝓝 y := hk
  have onV : Continuous (fun z : V ↦ f z.val) := continuous_factor U _ k
    (hb.comp continuous_subtype_val) (fun z ↦ z.2.1) (fun z ↦ z.2.2)
    (fun i ↦ (hw i).comp continuous_subtype_val)
  exact (continuousOn_iff_continuous_domRestrict.mpr onV y (mem_of_mem_nhds hv)).continuousAt hv

variable (ρ : PartitionOfUnity ι X) (hρ : ρ.IsSubordinate U)

private def weight (x : X) : StdSimplex ℝ ι where
  weights := Finsupp.ofSupportFinite (fun i ↦ ρ i x) (ρ.locallyFinite.point_finite x)
  nonneg i := ρ.nonneg i x
  total := by change ∑ i ∈ ρ.finsupport x, ρ i x = 1; exact ρ.sum_finsupport (mem_univ x)

private def assigned (x : X) : CoverRealization U :=
  ⟨x, weight ρ x, fun i hi ↦ hρ i (subset_closure (show x ∈ support (ρ i) from hi))⟩

include hρ in
private theorem near (ho : ∀ i, IsOpen (U i)) (x : X) :
    ∃ k : Finset ι, ∀ᶠ z in 𝓝 x, (∀ i ∈ k, z ∈ U i) ∧ ∀ i, i ∉ k → ρ i z = 0 := by
  obtain ⟨k, n, hn, hm, hs⟩ := PartitionOfUnity.exists_finset_nhds_support_subset hρ ho x
  refine ⟨k, Filter.mem_of_superset hn (fun z hz ↦ ⟨?_, ?_⟩)⟩
  · exact fun i hi ↦ (mem_iInter₂.mp (hm hz)) i hi
  · intro i hi; by_contra he; exact hi (hs z hz he)

/-- **A subordinate partition gives a section of the cover resolution.** For a family of
open sets and a subordinate partition of unity on the whole space, send a point to that
same point weighted by its partition coordinates. This is a continuous section into the
quotient topology, with no finiteness assumption on the index set.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, constructs this section
for an open cover of a paracompact space. Here an open family and a specified subordinate
partition of unity on the whole space suffice. -/
def sectionMap (ho : ∀ i, IsOpen (U i)) : C(X, CoverRealization U) :=
  ⟨assigned U ρ hρ, continuous_local U _ continuous_id (fun i ↦ (ρ i).continuous)
    (near U ρ hρ ho)⟩

@[simp] theorem proj_section (ho : ∀ i, IsOpen (U i)) (x : X) :
    proj U (sectionMap U ρ hρ ho x) = x := by rfl

theorem section_weights (ho : ∀ i, IsOpen (U i)) (x : X) (i : ι) :
    (sectionMap U ρ hρ ho x).coords.weights i = ρ i x := by rfl

private def mix (t : I) (w v : StdSimplex ℝ ι) : StdSimplex ℝ ι :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _)
    (by simp) w v

private theorem mix_weights (t : I) (w v : StdSimplex ℝ ι) (i : ι) :
    (mix t w v).weights i = (1 - t.val) * w.weights i + t.val * v.weights i := by
  simp [mix, StdSimplex.weights_convexCombPair, unitInterval.coe_symm_eq, smul_eq_mul]

private def blend (z : I × CoverRealization U) : CoverRealization U where
  base := z.2.base
  coords := mix z.1 z.2.coords (weight ρ z.2.base)
  mem_of_ne i hi := by
    by_contra hm; have hz := not_imp_not.mpr (z.2.mem_of_ne i) hm
    have hv := not_imp_not.mpr ((assigned U ρ hρ z.2.base).mem_of_ne i) hm
    simp only [not_not] at hz hv
    change (weight ρ z.2.base).weights i = 0 at hv
    simp [mix_weights, hz, hv] at hi

private theorem blend_cont_piece (ho : ∀ i, IsOpen (U i)) (k : Finset ι) :
    Continuous (fun z : I × Piece U k ↦ blend U ρ hρ (z.1, piece U k z.2)) := by
  classical
  let x : C(I × Piece U k, X) := ⟨fun z ↦ z.2.1.val,
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)⟩
  apply continuous_local U _ x.continuous
  · intro i
    change Continuous (fun z : I × Piece U k ↦
      (mix z.1 (z.2.2.map Subtype.val) (weight ρ (x z))).weights i)
    simp only [mix_weights]
    change Continuous (fun z : I × Piece U k ↦ (1 - z.1.val) *
      ((z.2.2.map Subtype.val : StdSimplex ℝ ι).weights i) + z.1.val * ρ i (x z))
    fun_prop
  · intro z; obtain ⟨s, hs⟩ := near U ρ hρ ho (x z)
    refine ⟨k ∪ s, ?_⟩
    filter_upwards [x.continuous.continuousAt.preimage_mem_nhds hs] with y hy
    refine ⟨fun i hi ↦ (Finset.mem_union.mp hi).elim (y.2.1.2 i) (hy.1 i), ?_⟩
    intro i hi; have h₁ : i ∉ k := fun h ↦ hi (Finset.mem_union_left _ h)
    have h₂ : i ∉ s := fun h ↦ hi (Finset.mem_union_right _ h)
    change (mix y.1 (y.2.2.map Subtype.val) (weight ρ (x y))).weights i = 0
    rw [mix_weights]; change _ * ((y.2.2.weights.mapDomain Subtype.val) i) + _ * ρ i (x y) = 0
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using h₁), hy.2 i h₂]; ring

-- Curry in time before descending the simplex charts, then evaluate. This uses the
-- compact-open exponential law with I and makes no product-quotient assumption on X.
private theorem blend_cont (ho : ∀ i, IsOpen (U i)) : Continuous (blend U ρ hρ) := by
  have track (z : CoverRealization U) : Continuous (fun t ↦ blend U ρ hρ (t, z)) := by
    obtain ⟨⟨k, y⟩, rfl⟩ := (isQuotientMap_attach U).surjective z
    exact (blend_cont_piece U ρ hρ ho k).comp (continuous_id.prodMk continuous_const)
  let g (z : CoverRealization U) : C(I, CoverRealization U) := ⟨_, track z⟩
  have cg : Continuous g := by
    apply (continuous_iff U g).mpr; intro k
    let H : C(Piece U k × I, CoverRealization U) :=
      ⟨fun z ↦ blend U ρ hρ (z.2, piece U k z.1),
        (blend_cont_piece U ρ hρ ho k).comp continuous_swap⟩
    exact H.curry.continuous
  exact continuous_eval.comp ((cg.comp continuous_snd).prodMk continuous_fst)

/-- **The cover realization deforms onto the partition section within each fiber.** For
an open cover with a subordinate partition on the whole base, the identity on the realization
is homotopic to the section composed with the projection. The homotopy fixes the section
pointwise and preserves the base point of every input at every time. Each weight is the
linear interpolation of its initial value and the partition value at the base point.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, constructs this deformation
for an open cover of a paracompact space. Here an open family and a specified subordinate
partition of unity on the whole space suffice. -/
def deformation (ho : ∀ i, IsOpen (U i)) :
    (.id (CoverRealization U) : C(_, _)).HomotopyRel
      ((sectionMap U ρ hρ ho).comp (proj U)) (range (sectionMap U ρ hρ ho)) where
  toFun := blend U ρ hρ
  continuous_toFun := blend_cont U ρ hρ ho
  map_zero_left z := by
    apply CoverRealization.ext
    · rfl
    · ext i; simp [blend, mix_weights]
  map_one_left z := by
    apply CoverRealization.ext
    · rfl
    · ext i; simp [sectionMap, assigned, blend, mix_weights, proj]
  prop' t z hz := by
    obtain ⟨x, rfl⟩ := hz; apply CoverRealization.ext
    · rfl
    ext i
    change (mix t (weight ρ x) (weight ρ x)).weights i = (weight ρ x).weights i
    rw [mix_weights]; ring

theorem deformation_base (ho : ∀ i, IsOpen (U i)) (t : I) (z : CoverRealization U) :
    proj U (deformation U ρ hρ ho (t, z)) = proj U z := by rfl

theorem deformation_weights (ho : ∀ i, IsOpen (U i)) (t : I) (z : CoverRealization U) (i : ι) :
    (deformation U ρ hρ ho (t, z)).coords.weights i =
      (1 - t.val) * z.coords.weights i + t.val * ρ i z.base := by
  exact mix_weights ..

/-- **An open cover of a paracompact Hausdorff space realizes its homotopy type.**
For an arbitrary indexed open cover of a paracompact normal space, the canonical projection
from its realization to the space is a homotopy equivalence. This applies in particular
to paracompact Hausdorff spaces. No contractibility of the covering sets or their
intersections is required.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), Proposition 4G.2, p. 459, for an
open cover of a paracompact space, whose proof uses a partition of unity subordinate to the
cover. Mathlib's `ParacompactSpace` includes no separation axiom, so normality is assumed
here: together with paracompactness it gives that subordinate partition of unity. In
particular the result applies to paracompact Hausdorff spaces. -/
def projectionEquiv [ParacompactSpace X] [NormalSpace X] (ho : ∀ i, IsOpen (U i))
    (hU : univ ⊆ ⋃ i, U i) : CoverRealization U ≃ₕ X := by
  let h := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho hU
  let f := h.choose
  have hf := h.choose_spec
  exact ⟨proj U, sectionMap U f hf ho, ⟨(deformation U f hf ho).toHomotopy.symm⟩,
    ⟨Homotopy.refl (.id X)⟩⟩

@[simp] theorem projectionEquiv_apply [ParacompactSpace X] [NormalSpace X] (ho : ∀ i, IsOpen (U i))
    (hU : univ ⊆ ⋃ i, U i) (z : CoverRealization U) : projectionEquiv U ho hU z = z.base := by rfl

omit [TopologicalSpace X] in
theorem piece_eq_iff {k l : Finset ι} (a : Piece U k) (b : Piece U l) :
    piece U k a = piece U l b ↔ a.1.val = b.1.val ∧
      a.2.map (Subtype.val : k → ι) = b.2.map (Subtype.val : l → ι) := by
  constructor
  · intro e; exact ⟨congrArg base e, congrArg coords e⟩
  · rintro ⟨hx, hw⟩; exact CoverRealization.ext hx hw

omit [TopologicalSpace X] in
theorem piece_base (k : Finset ι) (z : Piece U k) : (piece U k z).base = z.1.val := by rfl
omit [TopologicalSpace X] in
theorem piece_coords (k : Finset ι) (z : Piece U k) :
    (piece U k z).coords = z.2.map Subtype.val := by rfl

theorem isOpen_iff (s : Set (CoverRealization U)) : IsOpen s ↔ ∀ k, IsOpen (piece U k ⁻¹' s) := by
  rw [← (isQuotientMap_attach U).isCoinducing.isOpen_preimage]; exact isOpen_sigma_iff

private theorem map_val_injective (k : Finset ι) :
    Injective (StdSimplex.map (R := ℝ) (Subtype.val : k → ι)) := by
  intro a b h; apply StdSimplex.ext; ext i
  have e := congrArg (fun w : StdSimplex ℝ ι ↦ w.weights i.val) h
  simpa [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using e

omit [TopologicalSpace X] in
/-- **Chart identifications are precisely the common-face identifications.** Two points
in charts indexed by $k$ and $l$ are equal in the realization if and only if their base
points agree and their two local simplex coordinates come by face inclusion from one
simplex on $k\cap l$. The intersection may be smaller than either original index set.

Source: A. Hatcher, *Algebraic Topology*, author's online
edition (PDF dated 26 October 2022), proof of Proposition 4G.2, p. 459, for an open cover of a
paracompact space.
The common-face criterion for any indexed family of subsets is derived here. -/
theorem piece_eq_iff_commonFace [DecidableEq ι] {k l : Finset ι} (a : Piece U k) (b : Piece U l) :
    piece U k a = piece U l b ↔ a.1.val = b.1.val ∧ ∃ w : StdSimplex ℝ ↥(k ∩ l),
      w.map (fun i ↦ (⟨i.val, (Finset.mem_inter.mp i.2).1⟩ : k)) = a.2 ∧
      w.map (fun i ↦ (⟨i.val, (Finset.mem_inter.mp i.2).2⟩ : l)) = b.2 := by
  rw [piece_eq_iff]; apply and_congr_right; intro _
  let left (i : ↥(k ∩ l)) : k := ⟨i.val, (Finset.mem_inter.mp i.2).1⟩
  let right (i : ↥(k ∩ l)) : l := ⟨i.val, (Finset.mem_inter.mp i.2).2⟩
  constructor
  · intro eq
    obtain ⟨w, hw⟩ := exists_face (a.2.map Subtype.val) (k ∩ l) (by
      intro i hi; by_cases hk : i ∈ k
      · have hl : i ∉ l := fun h ↦ hi (Finset.mem_inter.mpr ⟨hk, h⟩)
        rw [eq]; exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hl)
      · exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hk))
    refine ⟨w, map_val_injective k ?_, map_val_injective l ?_⟩
    · change (w.map left).map Subtype.val = _; rw [← StdSimplex.map_comp]; exact hw
    · change (w.map right).map Subtype.val = _; rw [← StdSimplex.map_comp]; exact hw.trans eq
  · rintro ⟨w, ha, hb⟩; rw [← ha, ← hb, ← StdSimplex.map_comp, ← StdSimplex.map_comp]; rfl

private abbrev Labels (x : X) := {i : ι // x ∈ U i}

private def atPoint (x : X) (w : StdSimplex ℝ (Labels U x)) : CoverRealization U where
  base := x
  coords := w.map Subtype.val
  mem_of_ne i hi := by
    by_contra hx; exact hi (Finsupp.mapDomain_of_notMem_range w.weights i (by simpa using hx))

private theorem continuous_atPoint (x : X) : Continuous (atPoint U x) := by
  classical
  apply (StdSimplex.continuous_iff' ..).mpr; intro k
  let s := k.image (Subtype.val : Labels U x → ι)
  apply continuous_factor U (atPoint U x ∘ StdSimplex.map (Subtype.val : k → Labels U x)) s
  · exact continuous_const
  · intro _ i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact j.2
  · intro v i hi; change ((v.map Subtype.val).map Subtype.val).weights i = 0
    rw [StdSimplex.map_map]; apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, rfl⟩; exact hi (Finset.mem_image_of_mem _ j.2)
  · intro i; exact (StdSimplex.continuous_weights_apply ℝ i).comp ((StdSimplex.continuous_map ℝ
      (Subtype.val : Labels U x → ι)).comp (StdSimplex.continuous_map ℝ Subtype.val))

/-- **The fiber of the realization is the full simplex on the indices containing the point.**
For any family of sets and any base point, the subspace fiber of the projection is
homeomorphic to the simplex on all labels whose sets contain that point. For infinitely
many labels this simplex has the weak topology from its finite faces. For no labels
both spaces are empty. No openness or partition of unity is needed.

Source: The barycentric description of a fiber is in A. Hatcher,
*Algebraic Topology*, author's online edition (PDF dated 26 October 2022),
proof of Proposition 4G.2, p. 459. The homeomorphism with the weak simplex for
an arbitrary family is derived here. -/
def fiberHomeo (x : X) : StdSimplex ℝ {i : ι // x ∈ U i} ≃ₜ (proj U ⁻¹' {x}) := by
  classical
  let f (w : StdSimplex ℝ (Labels U x)) : proj U ⁻¹' {x} := ⟨atPoint U x w, rfl⟩
  have cf : Continuous f := (continuous_atPoint U x).subtype_mk _
  have inj : Injective f := by
    intro a b e; apply StdSimplex.ext; ext i
    have he := congrArg (fun z : proj U ⁻¹' {x} ↦ z.val.coords.weights i.val) e
    change a.weights.mapDomain Subtype.val i.val = b.weights.mapDomain Subtype.val i.val at he
    simpa only [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using he
  have sur : Surjective f := by
    intro z; have hx : z.val.base = x := z.2
    obtain ⟨w, hw⟩ := (StdSimplex.mem_range_map_iff (Subtype.val : Labels U x → ι) _).mpr (by
      intro i hn; by_contra h; exact hn ⟨⟨i, hx ▸ z.val.mem_of_ne i h⟩, rfl⟩)
    exact ⟨w, Subtype.ext (CoverRealization.ext hx.symm hw)⟩
  let e := Equiv.ofBijective f ⟨inj, sur⟩
  refine ⟨e, cf, ?_⟩
  rcases isEmpty_or_nonempty (Labels U x) with he|he
  · have : IsEmpty (StdSimplex ℝ (Labels U x)) :=
      ⟨fun w ↦ he.false w.nonempty.some⟩
    have := e.symm.isEmpty; exact continuous_of_discreteTopology
  · let j : ι → Labels U x := fun i ↦ if h : x ∈ U i then ⟨i, h⟩ else he.some
    have hj : j ∘ Subtype.val = id := by ext i; simp [j, i.2]
    have eq (z : proj U ⁻¹' {x}) : e.symm z = z.val.coords.map j := by
      obtain ⟨w, rfl⟩ := e.surjective z; rw [e.symm_apply_apply]
      change w = (w.map Subtype.val).map j
      rw [← StdSimplex.map_comp, hj, StdSimplex.map_id]
    have con : Continuous (fun z : proj U ⁻¹' {x} ↦ z.val.coords.map j) :=
      (StdSimplex.continuous_map ℝ j).comp ((continuous_coords U).comp continuous_subtype_val)
    exact con.congr fun z ↦ (eq z).symm

@[simp] theorem fiberHomeo_weight (x : X) (w : StdSimplex ℝ {i : ι // x ∈ U i})
    (j : {i : ι // x ∈ U i}) :
    ((fiberHomeo U x w).val.coords.weights j.val) = w.weights j :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective ..

end CoverRealization
end Topology
