/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.ContinuousMap.Basic
import MathlibExt.Topology.CWComplex.Normal

/-!
# Collapsing a nonempty CW subcomplex

Let $A$ be a nonempty subcomplex of a Hausdorff classical CW space $X$. In $X/A$ the
characteristic maps of the remaining cells are composed with the quotient map, and one extra
vertex represents $A$. The quotient topology is normal and Hausdorff. The named quotient CW
structure and separation witness can be installed locally to use the ordinary skeletal API.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  “Quotients”, p. 8, and Appendix, Proposition A.3, p. 522. Page numbers here are those of
  that edition.
-/

noncomputable section

open Set Metric Function

namespace Topology.CWComplex.Subcomplex

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable [CWComplex (univ : Set X)]
local notation "U" => (univ : Set X)

/-- **Cell labels for a subcomplex collapse.** Given a subcomplex $A$, in each dimension $n$
take a label for each original $n$-cell not in $A$, and in dimension zero take one additional
label. This indexing family can be formed even when $A$ is empty. For a Hausdorff ambient space
and nonempty $A$, `exists_quotientCWComplex` identifies it with the cells of the quotient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8, for the cells of a collapse of a nonempty subcomplex.
-/
public inductive QuotientCell (A : Subcomplex U) : ℕ → Type u where
  | kept {n : ℕ} (j : cell U n) (hj : j ∉ A.I n) : QuotientCell A n
  | vertex : QuotientCell A 0

private structure Data (A : Subcomplex U) (q : C(X, Y)) where
  a : A
  quotient : IsQuotientMap q
  ker : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A

namespace Data
variable {A : Subcomplex (univ : Set X)} {q : C(X, Y)} (h : Data A q)

private def point := q h.a

private theorem eq_point (x : X) : q x = h.point ↔ x ∈ A := by
  rw [point, h.ker]; exact ⟨fun e ↦ e.elim (fun h' ↦ h' ▸ h.a.2) And.left,
    fun hx ↦ Or.inr ⟨hx, h.a.2⟩⟩

-- The saturation of a closed set is either itself or its union with the closed subcomplex.
omit [CWComplex (univ : Set X)] in
private theorem closedMap_of_collapse {A : Set X} (hA : IsClosed A) (q : C(X, Y))
    (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) : IsClosedMap q := by
  intro T hT
  apply hq.isCoinducing.isClosed_preimage.mp
  by_cases ha : ∃ a ∈ T, a ∈ A
  · have he : q ⁻¹' (q '' T) = T ∪ A := by
      ext x; constructor
      · rintro ⟨z, hz, e⟩
        exact ((hk _ _).mp e).elim (fun he ↦ Or.inl (he ▸ hz)) (fun b ↦ Or.inr b.2)
      · rintro (hx | hx)
        · exact ⟨x, hx, rfl⟩
        · obtain ⟨z, hz, hb⟩ := ha; exact ⟨z, hz, (hk _ _).mpr (.inr ⟨hb, hx⟩)⟩
    exact he ▸ hT.union hA
  · have he : q ⁻¹' (q '' T) = T := by
      ext x; constructor
      · rintro ⟨z, hz, e⟩
        exact ((hk _ _).mp e).elim (fun he ↦ he ▸ hz) (fun b ↦ (ha ⟨z, hz, b.1⟩).elim)
      · exact fun hx ↦ ⟨x, hx, rfl⟩
    rwa [he]

include h in
private theorem closedMap : IsClosedMap q := closedMap_of_collapse A.closed q h.quotient h.ker

private def rep (y : Y) : X := (h.quotient.surjective y).choose
private theorem q_rep (y : Y) : q (h.rep y) = y := (h.quotient.surjective y).choose_spec
private theorem rep_q {x : X} (hx : x ∉ A) : h.rep (q x) = x :=
  ((h.ker _ _).mp (h.q_rep _)).elim id (fun e ↦ (hx e.2).elim)

private theorem off {n : ℕ} {j : cell U n} (hj : j ∉ A.I n) {x : X} (hx : x ∈ openCell n j) :
    x ∉ A := (A.disjoint_openCell_subcomplex_of_notMem hj).notMem_of_mem_left hx

-- Outside the collapsed subcomplex the section is uniquely determined and continuous.
private theorem rep_cont {n : ℕ} {j : cell U n} (hj : j ∉ A.I n) :
    ContinuousOn h.rep (q '' openCell n j) := by
  refine continuousOn_iff_isClosed.mpr fun T hT ↦ ⟨q '' T, h.closedMap T hT, ?_⟩
  ext y; constructor
  · rintro ⟨hy, hx⟩; exact ⟨⟨_, hy, h.q_rep _⟩, hx⟩
  · rintro ⟨⟨z, hz, he⟩, ⟨x, hx, rfl⟩⟩
    have hxA := off hj hx
    have ez : z = x := ((h.ker _ _).mp he).resolve_right (fun b ↦ hxA b.2)
    exact ⟨show h.rep (q x) ∈ T by rwa [h.rep_q hxA, ← ez], ⟨x, hx, rfl⟩⟩

private def oldChart {n : ℕ} (j : cell U n) (hj : j ∉ A.I n) : PartialEquiv (Fin n → ℝ) Y where
  toFun z := q (map n j z)
  invFun y := (map n j).symm (h.rep y)
  source := ball 0 1
  target := q '' openCell n j
  map_source' z hz := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  map_target' := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [h.rep_q (off hj (mem_image_of_mem _ hz)), (map n j).left_inv (by rwa [source_eq])]; exact hz
  left_inv' z hz := by
    rw [h.rep_q (off hj (mem_image_of_mem _ hz))]; exact (map n j).left_inv (by rwa [source_eq])
  right_inv' := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [h.rep_q (off hj (mem_image_of_mem _ hz)), (map n j).left_inv (by rwa [source_eq])]

private def chart : (n : ℕ) → QuotientCell A n → PartialEquiv (Fin n → ℝ) Y
  | _, .kept j hj => h.oldChart j hj
  | 0, .vertex => PartialEquiv.single ![] h.point

private theorem kept_image {n : ℕ} (j : cell U n) (hj : j ∉ A.I n) (s : Set (Fin n → ℝ)) :
    (h.chart n (.kept j hj)) '' s = q '' ((map n j) '' s) := by
  change (fun z ↦ q (map n j z)) '' s = _
  rw [image_image]

private theorem vertex_open : (h.chart 0 .vertex) '' ball 0 1 = {h.point} := by
  change (fun _ : Fin 0 → ℝ ↦ h.point) '' _ = _
  exact (nonempty_ball.mpr zero_lt_one).image_const _

private theorem vertex_closed : (h.chart 0 .vertex) '' closedBall 0 1 = {h.point} := by
  change (fun _ : Fin 0 → ℝ ↦ h.point) '' _ = _
  exact (nonempty_closedBall.mpr zero_le_one).image_const _

private theorem no_point {n : ℕ} {j : cell U n} (hj : j ∉ A.I n) : h.point ∉ q '' openCell n j := by
  rintro ⟨x, hx, he⟩; exact off hj hx ((h.eq_point x).mp he)

private theorem disjoint_cells : (univ : Set (Σ n, QuotientCell A n)).PairwiseDisjoint
    (fun i ↦ (h.chart i.1 i.2) '' ball 0 1) := by
  intro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
  apply disjoint_left.mpr; intro y hy hz
  change y ∈ (h.chart n i) '' ball 0 1 at hy
  change y ∈ (h.chart m j) '' ball 0 1 at hz
  cases i with
  | vertex =>
    rw [h.vertex_open] at hy; change y = h.point at hy; subst y
    cases j with
    | vertex => exact hne rfl
    | kept k hk => exact h.no_point hk (h.kept_image k hk _ ▸ hz)
  | kept i hi =>
    cases j with
    | vertex =>
      rw [h.vertex_open] at hz; change y = h.point at hz; subst y
      exact h.no_point hi (h.kept_image i hi _ ▸ hy)
    | kept j hj =>
      obtain ⟨x, hx, rfl⟩ := (h.kept_image i hi _ ▸ hy : y ∈ q '' openCell n i)
      obtain ⟨z, hz, e⟩ := (h.kept_image j hj _ ▸ hz : q x ∈ q '' openCell m j)
      have ex := ((h.ker _ _).mp e).resolve_right (fun b ↦ off hi hx b.2)
      subst z
      have hij := RelCWComplex.eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x, hx, hz⟩)
      cases hij; exact hne rfl

variable [T2Space X]

private theorem boundary_finite (n : ℕ) (i : QuotientCell A n) :
    ∃ S : Π m, Finset (QuotientCell A m), MapsTo (h.chart n i) (sphere 0 1)
      (⋃ (m < n) (j ∈ S m), (h.chart m j) '' closedBall 0 1) := by
  classical
  cases i with
  | vertex => exact ⟨fun _ ↦ ∅, by simp [sphere_eq_empty_of_subsingleton]⟩
  | kept i hi =>
    obtain ⟨S, hS⟩ := CWComplex.cellFrontier_subset_finite_closedCell n i
    -- Keep the lower cells outside A and replace any cells in A by the new vertex.
    let kept (m : ℕ) (j : cell U m) : Finset (QuotientCell A m) :=
      if hj : j ∈ A.I m then ∅ else {.kept j hj}
    let extra : (m : ℕ) → Finset (QuotientCell A m)
      | 0 => {.vertex}
      | _ + 1 => ∅
    refine ⟨fun m ↦ (S m).biUnion (kept m) ∪ extra m, ?_⟩
    intro z hz
    obtain ⟨m, hm, j, hj, hx⟩ : ∃ m < n, ∃ j ∈ S m, map n i z ∈ closedCell m j := by
      simpa only [mem_iUnion, exists_prop] using hS (show map n i z ∈ cellFrontier n i from
        ⟨z, hz, rfl⟩)
    simp only [mem_iUnion, exists_prop, Finset.mem_union, Finset.mem_biUnion]
    by_cases ha : j ∈ A.I m
    · refine ⟨0, Nat.zero_lt_of_lt hm, .vertex, Or.inr (by simp [extra]), ?_⟩
      rw [h.vertex_closed]
      exact (h.eq_point _).mpr (A.closedCell_subset_of_mem ha hx)
    · refine ⟨m, hm, .kept j ha, Or.inl ⟨j, hj, by simp [kept, ha]⟩, ?_⟩
      rw [h.kept_image]; exact ⟨_, hx, rfl⟩

private theorem weak_closed (T : Set Y)
    (ht : ∀ n j, IsClosed (T ∩ (h.chart n j) '' closedBall 0 1)) : IsClosed T := by
  apply h.quotient.isCoinducing.isClosed_preimage.mp
  apply (CWComplex.closed U _ (subset_univ _)).mpr
  intro n j
  by_cases hj : j ∈ A.I n
  · have hb (x : X) (hx : x ∈ closedCell n j) : q x = h.point :=
      (h.eq_point _).mpr (A.closedCell_subset_of_mem hj hx)
    by_cases hp : h.point ∈ T
    · rw [inter_eq_right.mpr (fun x hx ↦ show q x ∈ T by rwa [hb x hx])]
      exact isClosed_closedCell
    · rw [show q ⁻¹' T ∩ closedCell n j = ∅ from eq_empty_iff_forall_notMem.mpr (fun x hx ↦
          hp (hb x hx.2 ▸ hx.1))]; exact isClosed_empty
  · have hc := ht n (.kept j hj)
    rw [h.kept_image] at hc
    have he : q ⁻¹' (T ∩ q '' closedCell n j) ∩ closedCell n j = q ⁻¹' T ∩ closedCell n j := by
      ext x; exact ⟨fun e ↦ ⟨e.1.1, e.2⟩, fun e ↦ ⟨⟨e.1, ⟨x, e.2, rfl⟩⟩, e.2⟩⟩
    exact he ▸ (hc.preimage q.continuous).inter isClosed_closedCell

private theorem cover : ⋃ (n : ℕ) (j : QuotientCell A n), (h.chart n j) '' closedBall 0 1 =
    univ := by
  apply eq_univ_of_forall
  intro y; obtain ⟨x, rfl⟩ := h.quotient.surjective y
  have hx : x ∈ ⋃ (n : ℕ) (j : cell U n), closedCell n j := by
    rw [CWComplex.union]; exact mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hn
  simp only [mem_iUnion]
  by_cases ha : j ∈ A.I n
  · refine ⟨0, .vertex, ?_⟩; rw [h.vertex_closed]
    exact (h.eq_point _).mpr (A.closedCell_subset_of_mem ha hj)
  · exact ⟨n, .kept j ha, h.kept_image j ha _ ▸ mem_image_of_mem q hj⟩

@[instance_reducible] private def build : CWComplex (univ : Set Y) where
  cell := QuotientCell A
  map := h.chart
  source_eq n i := by
    cases i with
    | kept j hj => rfl
    | vertex => ext x; simp [chart, Matrix.empty_eq]
  continuousOn n i := by
    cases i with
    | kept j hj => exact q.continuous.comp_continuousOn (continuousOn n j)
    | vertex => exact continuousOn_const
  continuousOn_symm n i := by
    cases i with
    | kept j hj =>
      apply (continuousOn_symm n j).comp (h.rep_cont hj)
      rintro _ ⟨x, hx, rfl⟩; rw [h.rep_q (off hj hx)]
      obtain ⟨z, hz, rfl⟩ := hx; exact (map n j).map_source (by rwa [source_eq])
    | vertex => exact continuousOn_const
  pairwiseDisjoint' := h.disjoint_cells
  mapsTo' := h.boundary_finite
  closed' T _ := h.weak_closed T
  union' := h.cover

-- A nonempty subcomplex meets the zero-skeleton. Descend from any one of its cells using
-- closure-finiteness and disjointness from the open cells outside the subcomplex.
private theorem vertex_in (a : A) : ∃ j : cell U 0, j ∈ A.I 0 := by
  have lower (n : ℕ) (i : cell U n) (hi : i ∈ A.I n) : ∃ j : cell U 0, j ∈ A.I 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · subst n; exact ⟨i, hi⟩
      obtain ⟨x, hx⟩ := RelCWComplex.nonempty_cellFrontier hn i
      obtain ⟨S, hS⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
      have hm := hS hx; simp only [mem_iUnion, exists_prop] at hm
      obtain ⟨m, hm, j, _, hj⟩ := hm
      apply ih m hm j
      by_contra hn'; exact off hn' hj (A.cellFrontier_subset_of_mem hi hx)
  have ha : a.val ∈ ⋃ (n : ℕ) (j : A.I n), openCell (C := U) n j :=
    CWComplex.Subcomplex.union (C := U) (E := A) ▸ a.2
  obtain ⟨n, hn⟩ := mem_iUnion.mp ha; obtain ⟨j, _⟩ := mem_iUnion.mp hn
  exact lower n j j.2

private theorem skeleton_image (n : ℕ) : q '' (skeleton U n : Set X) =
    ⋃ (m : ℕ) (_ : m ≤ n) (j : QuotientCell A m), (h.chart m j) '' ball 0 1 := by
  have hpt : h.point ∈ q '' (skeleton U n : Set X) := by
    obtain ⟨j, hj⟩ := vertex_in h.a
    exact ⟨map 0 j 0, skeleton_mono (C := U) (by exact_mod_cast Nat.zero_le n)
        (openCell_subset_skeleton 0 j (map_zero_mem_openCell 0 j)),
      (h.eq_point _).mpr (A.openCell_subset_of_mem hj (map_zero_mem_openCell 0 j))⟩
  ext y; simp only [mem_iUnion, exists_prop]; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨m, hm, j, hj⟩ := (CWComplex.mem_skeleton_iff (C := U)).mp hx
    have hmn : m ≤ n := by exact_mod_cast hm
    by_cases ha : j ∈ A.I m
    · refine ⟨0, Nat.zero_le _, .vertex, ?_⟩; rw [h.vertex_open]
      exact (h.eq_point _).mpr (A.openCell_subset_of_mem ha hj)
    · exact ⟨m, hmn, .kept j ha, h.kept_image j ha _ ▸ mem_image_of_mem q hj⟩
  · rintro ⟨m, hm, j, hj⟩
    cases j with
    | vertex => rw [h.vertex_open] at hj; exact (show y = h.point from hj) ▸ hpt
    | kept j ha =>
      rw [h.kept_image] at hj; obtain ⟨x, hx, rfl⟩ := hj
      exact ⟨x, skeleton_mono (by exact_mod_cast hm) (openCell_subset_skeleton m j hx), rfl⟩

include h in
private theorem skeleton_quotient (n : ℕ) : IsQuotientMap (fun x : (skeleton U n : Set X) ↦
    (⟨q x, mem_image_of_mem q x.2⟩ : q '' (skeleton U n : Set X))) := by
  let S := (skeleton U n : Set X)
  let f : S → q '' S := fun x ↦ ⟨q x, mem_image_of_mem q x.2⟩
  have hc : Continuous f := (q.continuous.comp continuous_subtype_val).subtype_mk _
  have hs : IsClosedMap f := by
    intro T hT
    have he : f '' T = Subtype.val ⁻¹' (q '' (Subtype.val '' T)) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩; exact ⟨x, hx, Subtype.ext he⟩
    rw [he]; exact (h.closedMap _ ((skeleton U n).closed.isClosedMap_subtype_val _ hT)).preimage
      continuous_subtype_val
  exact hs.isQuotientMap hc (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

private theorem mem_subcomplex_skeleton {n : ℕ} {x : X} (hx : x ∈ skeleton U n) :
    x ∈ A ↔ x ∈ skeleton (A : Set X) n := by
  constructor
  · intro ha
    obtain ⟨m, hm, j, hj⟩ := (CWComplex.mem_skeleton_iff (C := U)).mp hx
    have hja : j ∈ A.I m := by by_contra hn; exact off hn hj ha
    exact (CWComplex.mem_skeleton_iff (C := (A : Set X))).mpr ⟨m, hm, ⟨j, hja⟩, hj⟩
  · intro hz
    exact (skeleton (A : Set X) n).subset_complex hz

end Data

variable [T2Space X]

/-- **Quotient of a CW complex by a nonempty subcomplex.** Let $X$ be a Hausdorff space with
a classical CW structure on all of $X$. Let $A$ be a nonempty subcomplex, $a\in A$, and let
$q:X\to Y$ be the quotient map that collapses $A$ to one point and makes no other
identifications. Then $Y$ carries a CW structure with one new vertex at $q(a)$ and one cell
in its original dimension for each cell outside $A$. If $j$ is such a $d$-cell with
characteristic map $\Phi_j:D^d\to X$, its new characteristic map is $q\circ\Phi_j$; restricting
it to the disk boundary gives the attaching map.
For each $n$, the union of the new open cells of dimensions at most $n$ is $q(X^n)$. With its
subspace topology this is a quotient of $X^n$ identifying precisely the points of $A^n$ and
making no other identifications. Thus the $n$-skeleton is $X^n/A^n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8. -/
public theorem exists_quotientCWComplex (A : Subcomplex (univ : Set X)) (a : A) (q : C(X, Y))
    (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) :
    ∃ K : CWComplex (univ : Set Y), letI := K
      ∃ e : ∀ n, QuotientCell A n ≃ cell (univ : Set Y) n,
        (∀ n (j : cell U n) (hj : j ∉ A.I n) z,
          map n (e n (.kept j hj)) z = q (map n j z)) ∧
        (∀ z, map 0 (e 0 .vertex) z = q a) ∧
        ∀ n : ℕ, q '' (skeleton U n : Set X) =
            (⋃ (m : ℕ) (_ : m ≤ n) (j : cell (univ : Set Y) m), openCell m j) ∧
          IsQuotientMap (fun x : (skeleton U n : Set X) ↦
            (⟨q x, mem_image_of_mem q x.2⟩ : q '' (skeleton U n : Set X))) ∧
          ∀ x z : (skeleton U n : Set X), q x = q z ↔ x = z ∨
            x.val ∈ skeleton (A : Set X) n ∧ z.val ∈ skeleton (A : Set X) n := by
  let h : Data A q := ⟨a, hq, hk⟩
  refine ⟨h.build, fun n ↦ Equiv.refl _, fun _ _ _ _ ↦ rfl, fun _ ↦ rfl, fun n ↦ ?_⟩
  refine ⟨h.skeleton_image n, h.skeleton_quotient n, fun x z ↦ ?_⟩
  rw [hk, Subtype.ext_iff, Data.mem_subcomplex_skeleton (A := A) x.2,
    Data.mem_subcomplex_skeleton (A := A) z.2]

/-- **Normality and Hausdorffness after collapsing a subcomplex.** Suppose $X$ is a Hausdorff
space with a classical CW structure, $A$ is a subcomplex, and $q:X\to Y$ is a quotient map
identifying exactly the equal pairs and pairs of points in $A$. Then $Y$ is normal and $T_1$,
hence Hausdorff. This includes $A=\varnothing$, when $q$ makes no identifications.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8, and Appendix, Proposition A.3, p. 522, for the
CW quotient construction and the separation properties of CW spaces. -/
public theorem quotientT4Space (A : Subcomplex (univ : Set X)) (q : C(X, Y))
    (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) : T4Space Y := by
  let _ : NormalSpace X := CWComplex.normalSpace_of_univ
  have hc := Data.closedMap_of_collapse A.closed q hq hk
  have : T1Space Y := ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hq.surjective y
    simpa using hc {x} isClosed_singleton⟩
  have : NormalSpace Y := ⟨fun s t hs ht hst ↦ by
    obtain ⟨u₁, u₂, hU, hV, hsU, htV, hUV⟩ := normal_separation (hs.preimage q.continuous)
      (ht.preimage q.continuous) (hst.preimage q)
    -- Keep the points of Y whose entire fiber is in the corresponding open set of X.
    refine ⟨kernImage q u₁, kernImage q u₂, isClosedMap_iff_kernImage.mp hc hU,
      isClosedMap_iff_kernImage.mp hc hV, subset_kernImage_iff.mpr hsU,
      subset_kernImage_iff.mpr htV, disjoint_left.mpr ?_⟩
    intro y hy hz; obtain ⟨x, rfl⟩ := hq.surjective y
    exact disjoint_left.mp hUV (hy (x := x) rfl) (hz (x := x) rfl)⟩
  infer_instance

/-- **The quotient CW structure.** Collapse a nonempty subcomplex $A$ of a Hausdorff classical
CW space $X$ via a quotient map $q:X\to Y$ making no other identifications. The quotient CW
structure on $Y$ keeps the cells outside $A$ and has one new vertex at the image of a chosen
point $a\in A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8. -/
@[instance_reducible] public def quotientCWComplex (A : Subcomplex (univ : Set X)) (a : A)
    (q : C(X, Y)) (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) :
    CWComplex (univ : Set Y) := (exists_quotientCWComplex A a q hq hk).choose

variable (A : Subcomplex (univ : Set X)) (a : A) (q : C(X, Y))
    (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A)

/-- **Cell labels of the quotient CW structure.** For the collapse of a nonempty subcomplex
$A$ of a Hausdorff classical CW space, the $n$-cell labels correspond bijectively to the
original $n$-cells outside $A$, with one additional label when $n=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8. -/
public def quotientCellEquiv (n : ℕ) : letI := quotientCWComplex A a q hq hk
    QuotientCell A n ≃ cell (univ : Set Y) n :=
  (exists_quotientCWComplex A a q hq hk).choose_spec.choose n

@[simp] public theorem quotientCellEquiv_kept_map {n : ℕ} (j : cell U n) (hj : j ∉ A.I n)
    (z : Fin n → ℝ) : letI := quotientCWComplex A a q hq hk
    map n (quotientCellEquiv A a q hq hk n (.kept j hj)) z = q (map n j z) :=
  (exists_quotientCWComplex A a q hq hk).choose_spec.choose_spec.1 n j hj z

@[simp] public theorem quotientCellEquiv_vertex_map (z : Fin 0 → ℝ) :
    letI := quotientCWComplex A a q hq hk
    map 0 (quotientCellEquiv A a q hq hk 0 .vertex) z = q a :=
  (exists_quotientCWComplex A a q hq hk).choose_spec.choose_spec.2.1 z

/-- **Skeleta of the named quotient CW structure.** For the collapse of a nonempty subcomplex
of a Hausdorff classical CW space, the $n$-skeleton of the quotient is the image of the
$n$-skeleton of the original space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8. -/
public theorem quotientCWComplex_skeleton (n : ℕ) :
    letI := quotientCWComplex A a q hq hk
    letI := quotientT4Space A q hq hk
    (skeleton (univ : Set Y) n : Set Y) = q '' (skeleton U n : Set X) := by
  let := quotientCWComplex A a q hq hk
  let := quotientT4Space A q hq hk
  rw [((exists_quotientCWComplex A a q hq hk).choose_spec.choose_spec.2.2 n).1]
  ext y; change y ∈ skeleton (univ : Set Y) n ↔ _
  rw [CWComplex.mem_skeleton_iff]; simp only [mem_iUnion, exists_prop]
  exact_mod_cast Iff.rfl

end Topology.CWComplex.Subcomplex
