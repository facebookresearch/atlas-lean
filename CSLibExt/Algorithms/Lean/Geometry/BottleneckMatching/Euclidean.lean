/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching
public import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Polygon
public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A checked convex-polygon solver with exact rational distances squared

Preserve the input order and output original pairs of vertex indices. We optimize exact
rational squares to avoid roundoff or evaluating a square root at every comparison. The
specification compares with actual real-plane segments and Euclidean distances, not
with the product space's maximum-coordinate metric.
-/

public section
namespace Cslib.Algorithms.Lean.BottleneckMatching
open NoncrossingPartition Cslib.Algorithms.Lean.Geometry

/-- **Array lookup in original coordinates.** An out-of-range index returns `(0,0)`.
The polygon solver uses only in-range indices; this helper does not reject an invalid ID.

Source: vertex-index convention in M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2). -/
@[expose] def vertex (pts : Array (ℚ × ℚ)) (i : ℕ) := pts.getD i (0,0)

/-- **Nonnegative squared Euclidean chord length for rational coordinates.** This is the
sum of squared coordinate differences, not a sum of distances over the matching.

Source: Euclidean longest-edge criterion in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1, p.
1](https://arxiv.org/pdf/1602.04922v1#page=1); exact squares are used for comparisons. -/
@[expose] def squared (pts : Array (ℚ × ℚ)) (i j : ℕ) : ℚ≥0 :=
  let a := vertex pts i; let b := vertex pts j
  ⟨(a.1-b.1)^2+(a.2-b.2)^2,by positivity⟩

private instance ccwDec (n : ℕ) (p : ℕ → ℚ × ℚ) : Decidable (StrictCCW n p) := by
  unfold StrictCCW; infer_instance
private instance orderDec (n : ℕ) (p : ℕ → ℚ × ℚ) : Decidable (BoundaryOrder n p) := by
  unfold BoundaryOrder; infer_instance

/-- **Real-plane point of the original rational vertex.** This coordinate pair carries
the affine structure used by `segment ℝ` in the planarity statement.

Source: planar segment model of M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
@[expose] def realVertex (pts : Array (ℚ × ℚ)) (i : ℕ) : ℝ × ℝ :=
  (((vertex pts i).1 : ℝ),((vertex pts i).2 : ℝ))

/-- **The same vertex with the Euclidean metric.** Use the two-dimensional inner-product
space rather than the default metric on a product of two scalar spaces.

Source: Euclidean length in M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
noncomputable def euclideanVertex (pts : Array (ℚ × ℚ)) (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(realVertex pts i).1,(realVertex pts i).2]

/-- **Exact squares equal the square of the actual Euclidean distance.** No floating-point
approximation is involved, including on ties.

Source: metric interpretation of the criterion of M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1](https://arxiv.org/pdf/1602.04922v1#page=1), verified here for rational input. -/
theorem dist_sq (pts : Array (ℚ × ℚ)) (i j : ℕ) :
    dist (euclideanVertex pts i) (euclideanVertex pts j) ^ 2 = ((squared pts i j : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [euclideanVertex,realVertex,squared,Real.dist_eq,sq_abs]

private theorem ccw_cast {n : ℕ} {p : ℕ → ℚ × ℚ} (h : StrictCCW n p) :
    StrictCCW n (fun i => ((p i).1,(p i).2) : ℕ → ℝ × ℝ) := by
  constructor
  · intro a ha b hb lt eq; apply h.1 a ha b hb lt; apply Prod.ext
    · have v : ((p a).1 : ℝ) = ((p b).1 : ℝ) := congrArg Prod.fst eq
      exact_mod_cast v
    · have v : ((p a).2 : ℝ) = ((p b).2 : ℝ) := congrArg Prod.snd eq
      exact_mod_cast v
  · intro a ha b hb c hc ab bc; have turn := h.2 a ha b hb c hc ab bc
    simp only [direction,cross,Prod.fst_sub,Prod.snd_sub] at turn ⊢; exact_mod_cast turn

/-- **The checked rational cyclic order is also strict convex boundary order in the real
plane.** Casting the coordinates preserves the sign tests, distinct vertices, and the
clockwise alternative.

Source: positive boundary order in M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2); cast and orientation handling proved here. -/
theorem boundary_real {pts : Array (ℚ × ℚ)} (h : BoundaryOrder pts.size (vertex pts)) :
    BoundaryOrder pts.size (realVertex pts) := by
  rcases h with ccw|cw
  · exact .inl (ccw_cast ccw)
  · exact .inr (ccw_cast cw)

/-- **Return the squared bottleneck and original chords of an optimal planar perfect
matching.** Accept strict convex boundary order in either orientation. Duplicate points,
collinear triples, and nonboundary order are rejected; the empty polygon has score zero,
two distinct points have their one chord, and odd cardinality gives no matching.

Source: convex-position bottleneck matching in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1.2, pp.
2–3](https://arxiv.org/pdf/1602.04922v1#page=2), using the standard interval recurrence. -/
def polygon (pts : Array (ℚ × ℚ)) : Option (ℚ≥0 × List (ℕ × ℕ)) :=
  if BoundaryOrder pts.size (vertex pts) then
    (solve (fun _ _ => true) (squared pts) pts.size).map fun e => (e.score,chords pts.size e.mate)
  else none

/-- **Exact polygon acceptance and optimal original drawing.** The solver succeeds
precisely on even lists in strict convex boundary order. Its listed chords are an actual
real-plane noncrossing perfect matching. Its value is their maximum squared length and
is no greater than that of *any* planar perfect matching of the input, independently of
how its partners are chosen.

Source: standard interval optimization reviewed by M. Savić and M. Stojaković, *Faster
Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2, pp. 2–3](https://arxiv.org/pdf/1602.04922v1#page=2); straight-segment realization
verified here. -/
theorem polygon_spec (pts : Array (ℚ × ℚ)) :
    ((polygon pts).isSome ↔ BoundaryOrder pts.size (vertex pts) ∧ pts.size % 2 = 0) ∧
    ∀ v edges, polygon pts = some (v,edges) → ∃ f, Planar pts.size (realVertex pts) f ∧
      edges = chords pts.size f ∧ longest pts.size (squared pts) f = v ∧
      IsLeast {b | ∃ g, Planar pts.size (realVertex pts) g ∧
        longest pts.size (squared pts) g = b} v := by
  by_cases ok : BoundaryOrder pts.size (vertex pts)
  · have realOk := boundary_real ok
    rw [polygon,ite_eq_left ok]; constructor
    · simp [unrestricted_iff,ok]
    · intro v edges h; obtain ⟨z,ret,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq; obtain ⟨⟨nested,_⟩,att,best⟩ := (solve_spec _ _ _).2 z ret
      have plane := (planar_iff_of_boundary realOk z.mate).mpr nested
      refine ⟨z.mate,plane,rfl,att,⟨_,plane,att⟩,?_⟩; rintro _ ⟨g,hg,rfl⟩
      exact best.2 ⟨g,⟨(planar_iff_of_boundary realOk g).mp hg,fun _ _ _ => rfl⟩,rfl⟩
  · simp [polygon,ok]

/-- **Sharp budget for the true maximum Euclidean edge length.** For a nonnegative real
budget `t`, the exact squared answer is at most `t²` if and only if a geometric perfect
matching exists whose every edge has Euclidean length at most `t`. Thus taking the
square root of the returned rational gives the optimum of the unsquared problem.

Source: longest *length* objective of M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
theorem euclidean_threshold {pts : Array (ℚ × ℚ)} (ok : BoundaryOrder pts.size (vertex pts))
    {t : ℝ} (nonneg : 0 ≤ t) :
    (∃ v edges, polygon pts = some (v,edges) ∧ ((v : ℚ) : ℝ) ≤ t^2) ↔
    ∃ f, Planar pts.size (realVertex pts) f ∧ OnChords 0 pts.size f
      (fun i j => dist (euclideanVertex pts i) (euclideanVertex pts j) ≤ t) := by
  have equiv (f : ℕ → ℕ) : (((longest pts.size (squared pts) f : ℚ≥0) : ℚ) : ℝ) ≤ t^2 ↔
      OnChords 0 pts.size f
        (fun i j => dist (euclideanVertex pts i) (euclideanVertex pts j) ≤ t) := by
    let S := (Finset.range pts.size).filter (fun i => i < f i)
    constructor
    · intro le i hi forward
      have m : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,forward⟩
      have up : squared pts i (f i) ≤ longest pts.size (squared pts) f :=
        Finset.le_sup (f := fun j => squared pts j (f j)) m
      have re : ((squared pts i (f i) : ℚ) : ℝ) ≤
          (((longest pts.size (squared pts) f : ℚ≥0) : ℚ) : ℝ) := by exact_mod_cast up
      have h := re.trans le; rw [← dist_sq] at h; simp only [zero_add]
      nlinarith [dist_nonneg (x := euclideanVertex pts i) (y := euclideanVertex pts (f i))]
    · intro cap; by_cases ne : S.Nonempty
      · obtain ⟨i,mi,eq⟩ := Finset.exists_mem_eq_sup S ne (fun j => squared pts j (f j))
        change (((S.sup _ : ℚ≥0) : ℚ) : ℝ) ≤ _; rw [eq,← dist_sq]
        obtain ⟨range,fw⟩ := Finset.mem_filter.mp mi; have h := cap i (Finset.mem_range.mp range) fw
        simp only [zero_add] at h; exact pow_le_pow_left₀ dist_nonneg h 2
      · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
        change (((S.sup _ : ℚ≥0) : ℚ) : ℝ) ≤ _; rw [empty]; simpa using sq_nonneg t
  obtain ⟨accept,spec⟩ := polygon_spec pts; constructor
  · rintro ⟨v,edges,ret,le⟩; obtain ⟨f,plane,_,att,_⟩ := spec _ _ ret
    exact ⟨f,plane,(equiv f).mp (att ▸ le)⟩
  · rintro ⟨g,plane,cap⟩; have nested := (planar_iff_of_boundary (boundary_real ok) g).mp plane
    obtain ⟨z,ret,_⟩ := (table_spec (fun _ _ => true) (squared pts) pts.size pts.size 0
      pts.size le_rfl (by simp)).2 g (longest pts.size (squared pts) g) nested
      ((within_iff ..).mpr ⟨fun _ _ _ => rfl,le_rfl⟩)
    have output : polygon pts = some (z.score,chords pts.size z.mate) := by
      rw [polygon,ite_eq_left ok]; change (lookup _ _ _).map _ = _; rw [ret]; rfl
    obtain ⟨_,_,_,_,best⟩ := spec _ _ output
    have le := best.2 ⟨g,plane,rfl⟩
    have realLe : ((z.score : ℚ) : ℝ) ≤
        (((longest pts.size (squared pts) g : ℚ≥0) : ℚ) : ℝ) := by exact_mod_cast le
    exact ⟨_,_,output,realLe.trans ((equiv g).mpr cap)⟩


/-- **Replay the original chord list as a geometric perfect matching.** Exactly `n/2`
segments are reported, each index occurs in exactly one segment, distinct reported
segments have disjoint point sets in the real plane, and each squared Euclidean length
respects the reported bound.

Source: original segment matching and bottleneck objective of M. Savić and M. Stojaković,
*Faster Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1
(2016), [§1, p. 1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
theorem polygon_certificate {pts : Array (ℚ × ℚ)} {v edges} (ret : polygon pts = some (v, edges)) :
    edges.Nodup ∧ 2*edges.length = pts.size ∧
    (∀ i < pts.size, ∃! e : ℕ × ℕ, e ∈ edges ∧ (e.1 = i ∨ e.2 = i)) ∧
    (∀ e ∈ edges, ∀ d ∈ edges, e ≠ d → Disjoint
      (segment ℝ (realVertex pts e.1) (realVertex pts e.2))
      (segment ℝ (realVertex pts d.1) (realVertex pts d.2))) ∧
    ∀ e ∈ edges, dist (euclideanVertex pts e.1) (euclideanVertex pts e.2) ^ 2 ≤ ((v : ℚ) : ℝ) := by
  obtain ⟨accept,spec⟩ := polygon_spec pts
  have order := (accept.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)).1
  obtain ⟨f,plane,rfl,att,_⟩ := spec _ _ ret
  have nested := (planar_iff_of_boundary (boundary_real order) f).mp plane
  obtain ⟨nd,len⟩ := plane.1.chord_count
  refine ⟨nd,len,fun _ h => nested.unique_chord h,?_,?_⟩
  · rintro ⟨a,b⟩ m ⟨c,d⟩ h ne
    obtain ⟨an,ab,rfl⟩ := mem_chords.mp m; obtain ⟨cn,cd,rfl⟩ := mem_chords.mp h
    exact plane.2 a an c cn ab cd (fun eq => ne (by rw [eq]))
  · rintro ⟨a,b⟩ m; obtain ⟨an,ab,rfl⟩ := mem_chords.mp m; rw [dist_sq,← att]
    have le : squared pts a (f a) ≤ longest pts.size (squared pts) f :=
      Finset.le_sup (f := fun i => squared pts i (f i))
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr an,ab⟩)
    exact_mod_cast le


/-- **The square root is the least feasible Euclidean length budget.** For the returned
rational square `v`, this is an attained bound over all actual noncrossing perfect
matchings. Nonnegativity in the set gives the empty matching the conventional length
zero rather than allowing arbitrary negative vacuous bounds.

Source: the Euclidean bottleneck objective in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1](https://arxiv.org/pdf/1602.04922v1#page=1), linked to the exact rational output here. -/
theorem least_euclidean_length {pts : Array (ℚ × ℚ)} {v edges}
    (ret : polygon pts = some (v, edges)) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ f, Planar pts.size (realVertex pts) f ∧ OnChords 0 pts.size f
      (fun i j => dist (euclideanVertex pts i) (euclideanVertex pts j) ≤ t)}
      (Real.sqrt ((v : ℚ) : ℝ)) := by
  have order := ((polygon_spec pts).1.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)).1
  have nonneg : 0 ≤ ((v : ℚ) : ℝ) := by exact_mod_cast v.property
  have eq := Real.sq_sqrt nonneg
  refine ⟨⟨Real.sqrt_nonneg _,
    (euclidean_threshold order (Real.sqrt_nonneg _)).mp ⟨_,_,ret,eq.ge⟩⟩,?_⟩
  rintro t ⟨ht,g,ok,bound⟩
  obtain ⟨a,l,h,le⟩ := (euclidean_threshold order ht).mpr ⟨g,ok,bound⟩
  rw [ret,Option.some.injEq] at h; cases h; nlinarith [Real.sqrt_nonneg ((v : ℚ) : ℝ)]

end Cslib.Algorithms.Lean.BottleneckMatching
