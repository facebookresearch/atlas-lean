/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import MathlibExt.Topology.TDA.RipsCech
import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.Minimal

/-!
# Open stars in a geometric simplicial complex

The carrier of a point is the unique smallest face containing it. We work with the actual
convex hulls in a real vector space. An open simplex is its hull minus its proper faces;
in particular the open simplex of a single vertex is the point itself. No finiteness of the
complex is needed for the intersection formula. Openness in the ambient subspace topology
is asserted below for finite complexes.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.C,
  Lemma 2C.2 and the proof of Theorem 2C.1, pp. 178–179. Page numbers here are those of
  that edition.
-/

public noncomputable section

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (K : SimplicialComplex ℝ E)

private theorem exists_carrier (x : K.space) :
    ∃ s ∈ K.faces, x.val ∈ convexHull ℝ (s : Set E) ∧
      ∀ t ∈ K.faces, x.val ∈ convexHull ℝ (t : Set E) → s ⊆ t := by
  classical
  let P (s : Finset E) := s ∈ K.faces ∧ x.val ∈ convexHull ℝ (s : Set E)
  obtain ⟨s, hs, hmin⟩ := exists_minimal_of_wellFoundedLT P (mem_space_iff.mp x.property)
  refine ⟨s, hs.1, hs.2, fun t ht hx => ?_⟩
  have hi : x.val ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs.1 ht]
    exact ⟨hs.2, hx⟩
  have hn : (s ∩ t).Nonempty := convexHull_nonempty_iff.mp ⟨_, hi⟩
  exact (hmin ⟨K.down_closed hs.1 Finset.inter_subset_left hn, hi⟩ Finset.inter_subset_left).trans
    Finset.inter_subset_right

/-- **The carrier of a point in a geometric simplicial complex.** Each point of a real
geometric simplicial complex belongs to a smallest closed simplex. Its vertex set is the
carrier of the point.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 103, condition (i) of a $\Delta$-complex structure (each point lies in
exactly one open simplex), and p. 107 (simplicial complexes are such complexes) (not read;
unverified); and §2.C, p. 178, for interiors of simplices ($\tau-\partial\tau$). The description
of the carrier as the smallest closed simplex containing the point is not stated there. -/
def carrierFace (x : K.space) : Finset E := (exists_carrier K x).choose

theorem carrierFace_mem (x : K.space) : K.carrierFace x ∈ K.faces :=
  (exists_carrier K x).choose_spec.1

theorem mem_hull_carrierFace (x : K.space) : x.val ∈ convexHull ℝ (K.carrierFace x : Set E) :=
  (exists_carrier K x).choose_spec.2.1

theorem carrierFace_subset_iff (x : K.space) {t : Finset E} (ht : t ∈ K.faces) :
    K.carrierFace x ⊆ t ↔ x.val ∈ convexHull ℝ (t : Set E) :=
  ⟨fun h => convexHull_mono (Finset.coe_subset.mpr h) (K.mem_hull_carrierFace x),
    (exists_carrier K x).choose_spec.2.2 t ht⟩

/-- **The open simplex of a face.** For a face $s$ of a real geometric simplicial complex,
the open simplex consists of the points of its convex hull outside the convex hull of every
proper subface. The definition uses the realization as its ambient type.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 178, for the interior defined by removing the boundary. -/
def openSimplex (s : Finset E) : Set K.space :=
  {x | x.val ∈ convexHull ℝ (s : Set E) ∧
    ∀ t ∈ K.faces, t ⊂ s → x.val ∉ convexHull ℝ (t : Set E)}

theorem mem_openSimplex_iff {s : Finset E} (hs : s ∈ K.faces) (x : K.space) :
    x ∈ K.openSimplex s ↔ K.carrierFace x = s := by
  constructor
  · rintro ⟨hx, hmin⟩
    have h := (K.carrierFace_subset_iff x hs).mpr hx
    exact h.antisymm (by
      by_contra he
      exact hmin _ (K.carrierFace_mem x) ⟨h, he⟩ (K.mem_hull_carrierFace x))
  · rintro rfl
    exact ⟨K.mem_hull_carrierFace x, fun t ht h hxt =>
      h.2 ((K.carrierFace_subset_iff x ht).mpr hxt)⟩

private theorem exists_mem_openSimplex {s : Finset E} (hs : s ∈ K.faces) :
    (K.openSimplex s).Nonempty := by
  classical
  have hn := K.nonempty_of_mem_faces hs
  have : Nonempty s := hn.to_subtype
  let U : Finset s := Finset.univ
  let p : s → E := Subtype.val
  let w := U.centroidWeights ℝ
  let c := U.affineCombination ℝ p w
  have hw : U.sum w = 1 := U.sum_centroidWeights_eq_one_of_nonempty _ Finset.univ_nonempty
  have hc : c ∈ convexHull ℝ (s : Set E) := by
    rw [← Subtype.range_coe (s := (s : Set E))]
    exact affineCombination_mem_convexHull (fun i _ => by simp [w]) hw
  refine ⟨⟨c, K.convexHull_subset_space hs hc⟩, hc, fun t _ ht hct => ?_⟩
  obtain ⟨v, hvs, hvt⟩ := Finset.exists_of_ssubset ht
  let i : s := ⟨v, hvs⟩
  have im : p '' (p ⁻¹' (t : Set E)) = t := Set.image_preimage_eq_of_subset (by
    change (t : Set E) ⊆ Set.range (Subtype.val : s → E)
    rw [Subtype.range_coe]
    exact Finset.coe_subset.mpr ht.1)
  have hm : c ∈ affineSpan ℝ (p '' (p ⁻¹' (t : Set E))) := by
    rw [im]
    exact convexHull_subset_affineSpan _ hct
  have zero := (K.indep hs).eq_zero_of_affineCombination_mem_affineSpan hw hm
    (Finset.mem_univ i) hvt
  have nz : (U.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr Finset.univ_nonempty
  exact (inv_ne_zero nz) zero

/-- **Open star of a face.** In a real geometric simplicial complex the open star of a face
$s$ is the union of the open simplices of all faces containing $s$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, definition preceding Lemma 2C.2, p. 178. -/
def openStar (s : Finset E) : Set K.space :=
  ⋃ t ∈ K.faces, ⋃ (_ : s ⊆ t), K.openSimplex t

theorem mem_openStar_iff (s : Finset E) (x : K.space) :
    x ∈ K.openStar s ↔ s ⊆ K.carrierFace x := by
  simp only [openStar, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hst, hx⟩
    rwa [(K.mem_openSimplex_iff ht x).mp hx]
  · intro h
    exact ⟨_, K.carrierFace_mem x, h, (K.mem_openSimplex_iff (K.carrierFace_mem x) x).mpr rfl⟩

/-- **Intersections of open vertex stars detect faces.** Let $s$ be a nonempty finite set of
points in the ambient real vector space of a geometric simplicial complex $K$. The intersection
of their open vertex stars equals the open star of $s$ in $|K|$. It is nonempty exactly when
$s$ is a face. A nonvertex has empty open star.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Lemma 2C.2, p. 178, for vertices of the complex. The ambient-point
convention is derived here. -/
theorem vertexStar_intersection {s : Finset E} (hs : s.Nonempty) :
    (⋂ v ∈ s, K.openStar {v}) = K.openStar s ∧ ((K.openStar s).Nonempty ↔ s ∈ K.faces) := by
  constructor
  · ext x
    simp only [mem_iInter, mem_openStar_iff, Finset.singleton_subset_iff]
    rfl
  · constructor
    · rintro ⟨x, hx⟩
      exact K.down_closed (K.carrierFace_mem x) ((K.mem_openStar_iff s x).mp hx) hs
    · intro h
      obtain ⟨x, hx⟩ := K.exists_mem_openSimplex h
      exact ⟨x, (K.mem_openStar_iff s x).mpr (((K.mem_openSimplex_iff h x).mp hx).ge)⟩

theorem iUnion_vertex_openStar : (⋃ v ∈ K.vertices, K.openStar {v}) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (K.carrierFace_mem x)
  have hv' := Finset.singleton_subset_iff.mpr hv
  exact mem_iUnion₂.mpr ⟨v, K.down_closed (K.carrierFace_mem x) hv' (Finset.singleton_nonempty v),
    (K.mem_openStar_iff _ x).mpr hv'⟩

/-- **The nerve of the open vertex stars recovers the original complex.** For a real geometric
simplicial complex $K$, index the open vertex stars in $|K|$ by ambient points, assigning the
empty set to nonvertices. The nonempty finite faces of the nerve are precisely those of $K$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Lemma 2C.2, p. 178, for intersections of vertex stars. The equality
with the nerve is derived here. -/
theorem nerve_vertex_openStar : MathlibExt.Topology.TDA.nerve (fun v => K.openStar {v}) =
    K.toPreAbstractSimplicialComplex := by
  apply SetLike.ext
  intro s
  change (s.Nonempty ∧ ∃ x, ∀ v ∈ s, x ∈ K.openStar {v}) ↔ s ∈ K.faces
  by_cases hs : s.Nonempty
  · rw [← (K.vertexStar_intersection hs).2, ← (K.vertexStar_intersection hs).1]
    simp only [hs, true_and, Set.Nonempty, mem_iInter]
  · exact ⟨fun h => (hs h.1).elim, fun h => (hs (K.nonempty_of_mem_faces h)).elim⟩

private theorem compl_openStar (s : Finset E) :
    (K.openStar s)ᶜ = ⋃ t ∈ {t ∈ K.faces | ¬s ⊆ t},
      Subtype.val ⁻¹' convexHull ℝ (t : Set E) := by
  ext x
  simp only [mem_compl_iff, mem_openStar_iff, mem_iUnion, mem_ofPred_eq, exists_prop, mem_preimage]
  exact ⟨fun h => ⟨_, ⟨K.carrierFace_mem x, h⟩, K.mem_hull_carrierFace x⟩,
    fun ⟨_, ⟨ht, hst⟩, hx⟩ h => hst (h.trans ((K.carrierFace_subset_iff x ht).mpr hx))⟩

/-- **Open stars are open in the realization of a finite geometric complex.** Let $K$ be a
real geometric simplicial complex with finitely many faces in a Hausdorff topological vector
space. The open star of each face is open in the subspace topology on $|K|$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 178, on open stars in the topology of a simplicial complex. The
finite-complex statement here uses the topology inherited from the ambient vector space. -/
theorem isOpen_openStar [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] (hK : K.faces.Finite) (s : Finset E) : IsOpen (K.openStar s) := by
  rw [← isClosed_compl_iff, K.compl_openStar]
  exact (hK.sep _).isClosed_biUnion fun t _ =>
    (t.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val

/-- **Open stars are relatively open on each closed simplex.** Let $K$ be a real geometric
simplicial complex in a Hausdorff topological vector space. On each closed simplex of $K$,
the inverse image of any open star is open. No local finiteness assumption is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 178 (open stars are open in the complex), read with the topology of
§2.1, p. 103, condition (iii) (not read; unverified); here each closed simplex carries the topology
of its convex hull in the ambient space. -/
theorem isOpen_preimage_openStar_face [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (s : Finset E) {t : Finset E} (ht : t ∈ K.faces) :
    let i (x : convexHull ℝ (t : Set E)) : K.space := ⟨x.val, K.convexHull_subset_space ht x.2⟩
    IsOpen (i ⁻¹' K.openStar s) := by
  classical
  intro i
  let bad := {u : Finset E | u ∈ K.faces ∧ u ⊆ t ∧ ¬s ⊆ u}
  have hf : bad.Finite := t.powerset.finite_toSet.subset fun u hu => Finset.mem_powerset.mpr hu.2.1
  rw [← isClosed_compl_iff]
  have eq : (i ⁻¹' K.openStar s)ᶜ = ⋃ u ∈ bad,
      Subtype.val ⁻¹' convexHull ℝ (u : Set E) := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_openStar_iff, mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨_, ⟨K.carrierFace_mem _, (K.carrierFace_subset_iff _ ht).mpr x.2, h⟩,
      K.mem_hull_carrierFace (i x)⟩, fun ⟨_, hu, hx⟩ h => hu.2.2
        (h.trans ((K.carrierFace_subset_iff (i x) hu.1).mpr hx))⟩
  rw [eq]
  exact hf.isClosed_biUnion fun u _ =>
    (u.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val

/-- **A vertex assignment respecting open stars sends faces to faces.** Suppose $f:|K|\to|L|$
is a map of real geometric realizations and $g$ assigns target points to source vertices.
If $f$ sends each open vertex star $\mathrm{st}(v)$ into $\mathrm{st}(g(v))$, the image under $g$ of
the vertices of each face of $K$ is a face of $L$. Distinct vertices may have the same image.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, proof of Theorem 2C.1, p. 178, where the vertices of each simplex are
shown to map to a simplex from $f(\mathrm{st}(v))\subseteq\mathrm{st}(g(v))$ via Lemma 2C.2. The
source's map is continuous; this statement does not assume continuity of $f$, which that step
does not use. -/
theorem image_mem_faces_of_mapsTo_openStar {F : Type*} [AddCommGroup F] [Module ℝ F] [DecidableEq F]
    (L : SimplicialComplex ℝ F) (f : K.space → L.space) (g : E → F)
    (h : ∀ v ∈ K.vertices, MapsTo f (K.openStar {v}) (L.openStar {g v}))
    {s : Finset E} (hs : s ∈ K.faces) : s.image g ∈ L.faces := by
  obtain ⟨x, hx⟩ := K.exists_mem_openSimplex hs
  have hx' := (K.mem_openSimplex_iff hs x).mp hx
  apply L.down_closed (L.carrierFace_mem (f x)) _
    (Finset.image_nonempty.mpr (K.nonempty_of_mem_faces hs))
  intro y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hvs := Finset.singleton_subset_iff.mpr hv
  have hvx := (K.mem_openStar_iff {v} x).mpr (hx' ▸ hvs)
  exact Finset.singleton_subset_iff.mp ((L.mem_openStar_iff _ _).mp
    (h v (K.down_closed hs hvs (Finset.singleton_nonempty v)) hvx))

end Geometry.SimplicialComplex
