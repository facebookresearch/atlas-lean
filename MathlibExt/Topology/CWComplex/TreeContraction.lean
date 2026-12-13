/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Graph
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CompactOpen

/-!
# Contraction of a CW tree to a vertex

A CW graph whose actual edges form a tree contracts to any chosen vertex by a homotopy fixing
that vertex. The same criterion applies to a spanning subcomplex, stated using the original
complex's vertices and its selected one-cells. The graph can be infinite and need not be
locally finite.

The unique simple walks towards the root give trajectories for the vertices. On each edge,
points travel along successively shorter tails of the trajectory from its farther endpoint.
The weak topology on the CW complex allows these motions to be pasted even at a vertex of
infinite degree.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.A,
  proof of Proposition 1A.1, p. 84, and the discussion of rooted trees and nonbacktracking
  edge paths on pp. 85–86. Page numbers here are those of that edition.
-/

open Set Function Topology unitInterval
noncomputable section
namespace Topology.CWComplex

namespace Tree

variable {Z V : Type*} [TopologicalSpace Z] {G : SimpleGraph V}

private def walkPath (pos : V → Z) (edge : ∀ {u v}, G.Adj u v → Path (pos u) (pos v))
    {u v} : G.Walk u v → Path (pos u) (pos v)
  | .nil => Path.refl _
  | .cons h p => (edge h).trans (walkPath pos edge p)

private def walkTo (T : G.IsTree) (r v : V) : G.Walk r v :=
  (T.existsUnique_path r v).choose

private lemma walkTo_path (T : G.IsTree) (r v : V) : (walkTo T r v).IsPath :=
  (T.existsUnique_path r v).choose_spec.1

private def vertexPath (pos : V → Z) (edge : ∀ {u v}, G.Adj u v → Path (pos u) (pos v))
    (T : G.IsTree) (r v : V) : Path (pos v) (pos r) := walkPath pos edge (walkTo T r v).reverse

private lemma vertexPath_root (pos : V → Z) (edge : ∀ {u v}, G.Adj u v → Path (pos u) (pos v))
    (T : G.IsTree) (r : V) : vertexPath pos edge T r r = Path.refl _ := by
  have h : walkTo T r r = .nil := ((T.existsUnique_path r r).choose_spec.2 .nil .nil).symm
  rw [vertexPath, h]
  rfl

private lemma vertexPath_adj (pos : V → Z) (edge : ∀ {u v}, G.Adj u v → Path (pos u) (pos v))
    (T : G.IsTree) (r : V) {u v} (h : G.Adj u v) :
    vertexPath pos edge T r u = (edge h).trans (vertexPath pos edge T r v) ∨
      vertexPath pos edge T r v = (edge h.symm).trans (vertexPath pos edge T r u) := by
  let pu := walkTo T r u
  have hu := walkTo_path T r u
  have hv := walkTo_path T r v
  by_cases hs : v ∈ pu.support
  · have he := T.isAcyclic.path_concat hv hu h.symm hs
    left
    unfold vertexPath
    rw [he, SimpleGraph.Walk.reverse_concat]
    rfl
  · have hs' := T.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hv hu h.symm hs
    have he := T.isAcyclic.path_concat hu hv h hs'
    right
    unfold vertexPath
    rw [he, SimpleGraph.Walk.reverse_concat]
    rfl

-- The first half of the concatenation is the edge. At coordinate s, start at time s/2.

private def sweep {a b r : Z} (c : Path a b) (d : Path b r) : C(I, C(I, Z)) :=
  ContinuousMap.curry ⟨fun st : I × I ↦ (c.trans d).extend
    (st.1.val / 2 + st.2.val * (1 - st.1.val / 2)), by fun_prop⟩

private lemma sweep_zero {a b r : Z} (c : Path a b) (d : Path b r) :
    sweep c d 0 = (c.trans d).toContinuousMap := by
  ext t
  change (c.trans d).extend _ = _
  simp [Path.extend_apply _ t.2]

private lemma sweep_one {a b r : Z} (c : Path a b) (d : Path b r) :
    sweep c d 1 = d.toContinuousMap := by
  ext t
  change (c.trans d).extend ((1 : ℝ) / 2 + t.val * (1 - 1 / 2)) = d t
  rw [Path.extend_trans_of_half_le _ _ (by linarith [t.2.1])]
  rw [show 2 * (1 / 2 + (t : ℝ) * (1 - 1 / 2)) - 1 = t by ring, Path.extend_apply d t.2]

private lemma sweep_start {a b r : Z} (c : Path a b) (d : Path b r) (s : I) :
    sweep c d s 0 = c s := by
  change (c.trans d).extend (s.val / 2 + 0 * (1 - s.val / 2)) = c s
  rw [zero_mul, add_zero, Path.extend_trans_of_le_half _ _ (by linarith [s.2.2])]
  rw [show 2 * ((s : ℝ) / 2) = s by ring, Path.extend_apply c s.2]

private lemma sweep_end {a b r : Z} (c : Path a b) (d : Path b r) (s : I) :
    sweep c d s 1 = r := by
  change (c.trans d).extend (s.val / 2 + 1 * (1 - s.val / 2)) = r
  rw [show s.val / 2 + 1 * (1 - s.val / 2) = 1 by ring]; simp

-- Parametrize each closed one-cell by the unit interval using its characteristic map.
open Metric

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

private abbrev Vx (C : Set X) [CWComplex C] := (OneSkeletonGraph C).vertexSet

private abbrev gr (C : Set X) [CWComplex C] := (OneSkeletonGraph C).toSimpleGraph

private def pt (v : Vx C) : C := ⟨RelCWComplex.map 0 v.val ![], closedCell_subset_complex 0 v.val
  (by simp [closedCell_zero_eq_singleton])⟩

private def arg (s : I) : Fin 1 → ℝ := fun _ ↦ 2 * s.val - 1

private lemma norm_arg (s : I) : ‖arg s‖ = |2 * s.val - 1| := by simp [arg, Pi.norm_def]

private lemma arg_mem (s : I) : arg s ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, norm_arg, abs_le]; constructor <;> linarith [s.2.1, s.2.2]

private lemma arg_interior (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) : arg s ∈ ball (0 : Fin 1 → ℝ) 1 := by
  rw [mem_ball_zero_iff, norm_arg, abs_lt]
  have ha : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 (fun h ↦ h0 (Subtype.ext h.symm))
  have hb : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun h ↦ h1 (Subtype.ext h))
  constructor <;> linarith

private def arc (e : cell C 1) : C(I, C) where
  toFun s := ⟨RelCWComplex.map 1 e (arg s), closedCell_subset_complex _ _ ⟨_, arg_mem s, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk
    ((RelCWComplex.continuousOn 1 e).comp_continuous
      (show Continuous arg by unfold arg; fun_prop) arg_mem) _

private lemma range_arc (e : cell C 1) : range (fun s : I ↦ (arc e s).val) = closedCell 1 e := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, arg_mem s, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : |w 0| ≤ 1 := by simpa [mem_closedBall_zero_iff, Pi.norm_def] using hw
    let s : I := ⟨(w 0 + 1) / 2, by
      obtain ⟨h1, h2⟩ := abs_le.mp hw'
      constructor <;> linarith⟩
    refine ⟨s, congrArg (RelCWComplex.map 1 e) ?_⟩
    funext i
    fin_cases i
    dsimp [arg, s]
    ring

private lemma ends_arc (e : cell C 1) : cellFrontier 1 e = {(arc e 0).val, (arc e 1).val} := by
  rw [cellFrontier_one_eq, image_pair]
  have h0 : arg 0 = -1 := by funext i; simp [arg]
  have h1 : arg 1 = 1 := by funext i; norm_num [arg]
  simp [arc, h0, h1]

private lemma endpoint_vertex (e : cell C 1) (s : I) (hs : s = 0 ∨ s = 1) :
    ∃ v : Vx C, pt v = arc e s := by
  obtain ⟨a, b, hab⟩ := exists_cellFrontier_one_eq e
  have hm : (arc e s).val ∈ cellFrontier 1 e := by rw [ends_arc]; rcases hs with rfl | rfl <;> simp
  rw [hab, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hm
  rcases hm with h | h
  · exact ⟨⟨a, mem_univ _⟩, Subtype.ext h.symm⟩
  · exact ⟨⟨b, mem_univ _⟩, Subtype.ext h.symm⟩

private def src (e : cell C 1) : Vx C := (endpoint_vertex e 0 (.inl rfl)).choose

private def dst (e : cell C 1) : Vx C := (endpoint_vertex e 1 (.inr rfl)).choose

private lemma pt_src (e : cell C 1) : pt (src e) = arc e 0 :=
  (endpoint_vertex e 0 (.inl rfl)).choose_spec

private lemma pt_dst (e : cell C 1) : pt (dst e) = arc e 1 :=
  (endpoint_vertex e 1 (.inr rfl)).choose_spec

private lemma link (e : cell C 1) : (OneSkeletonGraph C).IsLink e (src e).val (dst e).val := by
  rw [OneSkeletonGraph.isLink_iff_pair, ends_arc, ← pt_src, ← pt_dst]
  rfl

private def path (e : cell C 1) : Path (pt (src e)) (pt (dst e)) :=
  ⟨arc e, (pt_src e).symm, (pt_dst e).symm⟩

private lemma pt_inj : Injective (pt (C := C)) := fun _ _ h ↦ Subtype.ext <|
  injective_map_zero C (congrArg Subtype.val h)

private lemma arc_mem_openCell (e : cell C 1) {s : I} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (arc e s).val ∈ openCell 1 e := ⟨_, arg_interior s h0 h1, rfl⟩

private lemma arc_inj_interior (e : cell C 1) {s t : I} (hs : s ≠ 0 ∧ s ≠ 1)
    (ht : t ≠ 0 ∧ t ≠ 1) (h : arc e s = arc e t) : s = t := by
  have ha (z : I) (hz : z ≠ 0 ∧ z ≠ 1) : arg z ∈ (RelCWComplex.map 1 e).source := by
    rw [source_eq]
    exact arg_interior z hz.1 hz.2
  have heq := (RelCWComplex.map 1 e).injOn (ha s hs) (ha t ht) (congrArg Subtype.val h)
  exact Subtype.ext (by have := congrFun heq 0; dsimp [arg] at this; linarith)

private lemma edge_rep [hs : (OneSkeletonGraph C).Simple] {u v : Vx C} (h : (gr C).Adj u v) :
    ∃ c : Path (pt u) (pt v), ∀ e : cell C 1,
      (src e = u → dst e = v → ∀ s, c s = arc e s) ∧
      (src e = v → dst e = u → ∀ s, c s = arc e (σ s)) := by
  obtain ⟨e, he⟩ := h.2
  have uniq {e' : cell C 1} (he' : (OneSkeletonGraph C).IsLink e' u.val v.val) : e' = e :=
    he'.eq he
  have heq := (link e).isLink_iff.mp he
  rcases heq with ⟨a, b⟩ | ⟨a, b⟩
  · have ha : src e = u := Subtype.ext a
    have hb : dst e = v := Subtype.ext b
    refine ⟨(path e).cast (congrArg pt ha.symm) (congrArg pt hb.symm), fun e' ↦ ⟨?_, ?_⟩⟩
    · intro h₁ h₂
      have h' := link e'
      rw [h₁, h₂] at h'
      have heq := uniq h'
      subst e'
      intro s
      rfl
    · intro h₁ h₂
      have h' := (link e').symm
      rw [h₁, h₂] at h'
      have := uniq h'
      subst e'
      exact (h.ne (ha.symm.trans h₁)).elim
  · have ha : src e = v := Subtype.ext a
    have hb : dst e = u := Subtype.ext b
    refine ⟨(path e).symm.cast (congrArg pt hb.symm) (congrArg pt ha.symm), fun e' ↦ ⟨?_, ?_⟩⟩
    · intro h₁ h₂
      have h' := link e'
      rw [h₁, h₂] at h'
      have := uniq h'
      subst e'
      exact (h.ne (h₁.symm.trans ha)).elim
    · intro h₁ h₂
      have h' := (link e').symm
      rw [h₁, h₂] at h'
      have := uniq h'
      subst e'
      intro s
      rfl

private def edgePath [hs : (OneSkeletonGraph C).Simple] {u v : Vx C} (h : (gr C).Adj u v) :=
  (edge_rep h).choose

private lemma exists_edge_motion [(OneSkeletonGraph C).Simple] (T : (gr C).IsTree) (r : Vx C)
    (e : cell C 1) :
    let F := vertexPath pt (fun {_ _} h ↦ edgePath h) T r
    ∃ H : C(I, C(I, C)), H 0 = (F (src e)).toContinuousMap ∧ H 1 = (F (dst e)).toContinuousMap ∧
      ∀ s, H s 0 = arc e s ∧ H s 1 = pt r := by
  let F := vertexPath pt (fun {_ _} h ↦ edgePath h) T r
  have adj : (gr C).Adj (src e) (dst e) :=
    ⟨fun h ↦ (link e).adj.ne (congrArg Subtype.val h), e, link e⟩
  have ef : edgePath adj = path e :=
    Path.ext (funext ((edge_rep adj).choose_spec e |>.1 rfl rfl))
  have er : edgePath adj.symm = (path e).symm :=
    Path.ext (funext ((edge_rep adj.symm).choose_spec e |>.2 rfl rfl))
  rcases vertexPath_adj pt (fun {_ _} h ↦ edgePath h) T r adj with h | h
  · change F (src e) = (edgePath adj).trans _ at h
    rw [ef] at h
    refine ⟨sweep (path e) (F (dst e)), ?_, sweep_one .., fun s ↦ ⟨sweep_start .., sweep_end ..⟩⟩
    change _ = (F (src e)).toContinuousMap
    rw [h, sweep_zero]
  · change F (dst e) = (edgePath adj.symm).trans _ at h
    rw [er] at h
    let H := sweep (path e).symm (F (src e))
    refine ⟨H.comp ⟨σ, unitInterval.continuous_symm⟩, ?_, ?_, fun s ↦ ⟨?_, sweep_end ..⟩⟩
    · simpa [H] using sweep_one (path e).symm (F (src e))
    · change H (σ 1) = (F (dst e)).toContinuousMap
      simp [H, h, sweep_zero, F]
    · change H (σ s) 0 = arc e s
      rw [show H (σ s) 0 = (path e).symm (σ s) from sweep_start ..]
      simp [Path.symm_apply, path]

private abbrev Present (C : Set X) [CWComplex C] := Vx C ⊕ (cell C 1 × I)

private def atPoint : Present C → C := Sum.elim pt (fun es ↦ arc es.1 es.2)

private lemma onto (hd : ∀ n, IsEmpty (cell C (n + 2))) : Surjective (atPoint (C := C)) := by
  intro x
  have hx := (iUnion_openCell_eq_complex (C := C)).ge x.2
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨e, he⟩ := mem_iUnion.mp hn
  match n with
  | 0 =>
    rw [openCell_zero_eq_singleton] at he
    exact ⟨.inl ⟨e, mem_univ _⟩, Subtype.ext he.symm⟩
  | 1 =>
    obtain ⟨s, hs⟩ := (range_arc e).symm ▸ openCell_subset_closedCell 1 e he
    exact ⟨.inr (e, s), Subtype.ext hs⟩
  | n + 2 => exact (hd n).false e |>.elim

private lemma arc_ne_vertex (e : cell C 1) {s : I} (hs : s ≠ 0 ∧ s ≠ 1) (v : Vx C) :
    arc e s ≠ pt v := by
  intro h
  have a := arc_mem_openCell e hs.1 hs.2
  rw [h] at a
  have b : (pt v).val ∈ openCell 0 v.val := by simp [pt, openCell_zero_eq_singleton]
  exact (disjoint_openCell_of_ne (show (⟨1, e⟩ : Σ n, cell C n) ≠ ⟨0, v.val⟩ by simp)).le_bot ⟨a, b⟩

-- The CW weak topology gives continuity from compatible maps on vertices and closed edges.

private lemma paste [T2Space X] (hd : ∀ n, IsEmpty (cell C (n + 2)))
    {Y : Type*} [TopologicalSpace Y] (vMap : Vx C → Y) (cMap : cell C 1 → C(I, Y))
    (h0 : ∀ e, cMap e 0 = vMap (src e)) (h1 : ∀ e, cMap e 1 = vMap (dst e)) :
    ∃ F : C(C, Y), (∀ v, F (pt v) = vMap v) ∧ (∀ e s, F (arc e s) = cMap e s) := by
  let val : Present C → Y := Sum.elim vMap (fun es ↦ cMap es.1 es.2)
  have cases' (P : C → Y → Prop) (hv : ∀ v, P (pt v) (vMap v))
      (hi : ∀ e (s : I), (s ≠ 0 ∧ s ≠ 1) → P (arc e s) (cMap e s)) (z : Present C) :
      P (atPoint z) (val z) := by
    rcases z with v | ⟨e, s⟩
    · exact hv v
    · change P (arc e s) (cMap e s)
      by_cases a : s = 0
      · simpa [a, h0, ← pt_src] using hv (src e)
      by_cases b : s = 1
      · simpa [b, h1, ← pt_dst] using hv (dst e)
      exact hi e s ⟨a, b⟩
  have compat : ∀ a b : Present C, atPoint a = atPoint b → val a = val b := by
    apply fun a ↦ cases' (fun x v ↦ ∀ b : Present C, x = atPoint b → v = val b) ?_ ?_ a
    · intro v b
      apply cases' (fun x y ↦ pt v = x → vMap v = y) ?_ ?_ b
      · intro w he
        rw [pt_inj he]
      · intro e s hs he
        exact (arc_ne_vertex e hs v he.symm).elim
    · intro e s hs b
      apply cases' (fun x y ↦ arc e s = x → cMap e s = y) ?_ ?_ b
      · intro v he
        exact (arc_ne_vertex e hs v he).elim
      · intro e' t ht he
        have ha := arc_mem_openCell e hs.1 hs.2
        have hb := arc_mem_openCell e' ht.1 ht.2
        rw [← he] at hb
        have hh := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨_, ha, hb⟩)
        have : e = e' := sigma_mk_injective hh
        subst e'
        rw [arc_inj_interior e hs ht he]
  let F : C → Y := fun x ↦ val ((onto hd x).choose)
  have hF (a : Present C) : F (atPoint a) = val a := compat _ a (onto hd (atPoint a)).choose_spec
  have hv (v : Vx C) : F (pt v) = vMap v := hF (.inl v)
  have he (e : cell C 1) (s : I) : F (arc e s) = cMap e s := hF (.inr (e, s))
  refine ⟨⟨F, continuous_iff_isClosed.mpr fun A hA ↦ ?_⟩, hv, he⟩
  -- Check inverse images of closed sets on each closed cell, not by local finiteness.
  let S := Subtype.val '' (F ⁻¹' A)
  have hS : IsClosed S := by
    apply (CWComplex.closed C S (by rintro x ⟨y, hy, rfl⟩; exact y.2)).mpr
    intro n i
    match n with
    | 0 =>
      rw [closedCell_zero_eq_singleton]
      by_cases h : RelCWComplex.map 0 i ![] ∈ S
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h)]; exact isClosed_singleton
      · have h' : Disjoint S {RelCWComplex.map 0 i ![]} := by simpa using h
        rw [h'.inter_eq]
        exact isClosed_empty
    | 1 =>
      have eqn : S ∩ closedCell 1 i = (fun t : I ↦ (arc i t).val) '' ((cMap i) ⁻¹' A) := by
        ext x
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hc⟩
          obtain ⟨s, hs⟩ := (range_arc i).symm ▸ hc
          have hh : arc i s = y := Subtype.ext hs
          refine ⟨s, ?_, hs⟩
          change cMap i s ∈ A
          rwa [← he, hh]
        · rintro ⟨s, hs, rfl⟩
          refine ⟨⟨arc i s, ?_, rfl⟩, (range_arc i) ▸ mem_range_self s⟩
          change F (arc i s) ∈ A
          rwa [he]
      rw [eqn]
      exact (continuous_subtype_val.comp (arc i).continuous).isClosedMap _
        (hA.preimage (cMap i).continuous)
    | n + 2 => exact ((hd n).false i).elim
  simpa [S] using hS.preimage (continuous_subtype_val (p := fun x ↦ x ∈ C))

private lemma contract [T2Space X] [(OneSkeletonGraph C).Simple]
    (hd : ∀ n, IsEmpty (cell C (n + 2)))
    (T : (gr C).IsTree) (r : Vx C) :
    Nonempty ((ContinuousMap.id C).HomotopyRel (.const C (pt r)) {pt r}) := by
  let F := vertexPath pt (fun {_ _} h ↦ edgePath h) T r
  -- Paste trajectories as points of the compact-open path space, then evaluate in time.
  choose H h0 h1 hside using exists_edge_motion T r
  obtain ⟨K, hv, he⟩ := paste hd (fun v ↦ (F v).toContinuousMap) H h0 h1
  refine ⟨⟨⟨⟨fun z : I × C ↦ K z.2 z.1, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · intro x
    obtain ⟨v | ⟨e, s⟩, rfl⟩ := onto hd x
    · change K (pt v) 0 = pt v
      rw [hv]
      exact (F v).source
    · change K (arc e s) 0 = arc e s
      rw [he]
      exact (hside e s).1
  · intro x
    obtain ⟨v | ⟨e, s⟩, rfl⟩ := onto hd x
    · change K (pt v) 1 = pt r
      rw [hv]
      exact (F v).target
    · change K (arc e s) 1 = pt r
      rw [he]
      exact (hside e s).2
  · intro t x hx
    obtain rfl : x = pt r := hx
    change K (pt r) t = pt r
    rw [hv]
    change vertexPath pt _ T r r t = _
    rw [vertexPath_root]
    rfl

end Tree

private def spanningVertexEquiv {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (A : Subcomplex C) (hv : A.I 0 = univ) :
    (OneSkeletonGraph (A : Set X)).vertexSet ≃ (OneSkeletonGraph C).vertexSet where
  toFun v := ⟨v.val.val, mem_univ _⟩
  invFun v := ⟨⟨v.val, hv ▸ mem_univ _⟩, mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def spanningGraphIso {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (A : Subcomplex C) (hv : A.I 0 = univ) :
    (OneSkeletonGraph (A : Set X)).toSimpleGraph ≃g
      ((OneSkeletonGraph C).restrict (A.I 1)).toSimpleGraph where
  toEquiv := spanningVertexEquiv A hv
  map_rel_iff' {a b} := by
    constructor
    · rintro ⟨hne, e, he, hlink⟩
      exact ⟨fun hab ↦ hne (congrArg (spanningVertexEquiv A hv) hab), ⟨e, he⟩, hlink⟩
    · rintro ⟨hne, e, hlink⟩
      exact ⟨fun hab ↦ hne ((spanningVertexEquiv A hv).injective hab), e.val, e.2, hlink⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- **A CW tree contracts to any chosen vertex while fixing it.** Let $C$ be a CW complex in a
Hausdorff space, with no cells of dimension two or higher. Suppose its one-cells have no loops
or parallel pairs, and its incidence graph on the vertices is connected and acyclic. For every
vertex $v$ there is a homotopy from the identity of $C$ to the constant map at $v$ that keeps
$v$ fixed throughout.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=93),
online edition, §1.A, proof of Proposition 1A.1, p. 84, and the rooted-tree and circle-subgraph
characterizations, pp. 85–86. Here the absence of cycles is expressed by edge incidence. -/
public theorem exists_contraction_to_vertex_of_isTree
    (hd : ∀ n, IsEmpty (cell C (n + 2))) [(OneSkeletonGraph C).Simple]
    (hT : (OneSkeletonGraph C).toSimpleGraph.IsTree) (v : cell C 0) :
    let x : C := ⟨RelCWComplex.map 0 v ![], closedCell_subset_complex 0 v
      (by simp [closedCell_zero_eq_singleton])⟩
    Nonempty ((ContinuousMap.id C).HomotopyRel (.const C x) {x}) :=
  Tree.contract hd hT (⟨v, mem_univ _⟩ : Tree.Vx C)

/-- **A spanning tree subcomplex is contractible.** Let $A$ be a subcomplex of a CW complex
$C$ in a Hausdorff space. Suppose $A$ contains all vertices of $C$ and no cells of dimension
two or higher. If its selected one-cells on those vertices have no loops or parallel pairs and
form a connected acyclic graph, the underlying space of $A$ is contractible.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=93),
online edition, §1.A, proof of Proposition 1A.1, p. 84, and the characterization by the absence
of circle subgraphs on p. 86, applied to the selected one-dimensional subcomplex. -/
public theorem contractibleSpace_of_spanningTree (A : Subcomplex C) (hv : A.I 0 = univ)
    (hd : ∀ n, A.I (n + 2) = ∅) (hs : ((OneSkeletonGraph C).restrict (A.I 1)).Simple)
    (hT : ((OneSkeletonGraph C).restrict (A.I 1)).toSimpleGraph.IsTree) : ContractibleSpace A := by
  have hsA : (OneSkeletonGraph (A : Set X)).Simple := by
    refine @Graph.Simple.mk _ _ _ ⟨fun e v h ↦ ?_⟩ ?_
    · exact hs.not_isLoopAt e.val v.val ⟨e.2, h⟩
    · intro e f u v he hf
      exact Subtype.ext (hs.eq_of_isLink (e := e.val) (f := f.val) (x := u.val) (y := v.val)
        ⟨e.2, he⟩ ⟨f.2, hf⟩)
  have hdim (n : ℕ) : IsEmpty (cell (A : Set X) (n + 2)) :=
    ⟨fun e ↦ show False from (hd n ▸ e.2 : e.val ∈ (∅ : Set (cell C (n + 2)))).elim⟩
  have tree := (spanningGraphIso A hv).isTree_iff.mpr hT
  let v := tree.connected.nonempty.some
  obtain ⟨H⟩ := exists_contraction_to_vertex_of_isTree hdim tree v.val
  exact (contractible_iff_id_nullhomotopic A).mpr ⟨_, ⟨H.toHomotopy⟩⟩

open Topology.CWComplex.Tree in
private theorem extend_from_assignment (A : Subcomplex C)
    (hd : ∀ n, IsEmpty (cell C (n + 2))) {Y : Type*} [TopologicalSpace Y] (f : C(↥A, Y))
    (v : C → Y) (ha : ∀ a : A, v (inclusion A.subset_complex a) = f a)
    (hj : ∀ {x y : C}, Joined x y → Joined (v x) (v y)) :
    ∃ F : C(↥C, Y), (∀ a : A, F (inclusion A.subset_complex a) = f a) ∧
      ∀ x, Joined (F x) (v x) := by
  classical
  have inc (e : cell C 1) (he : e ∈ A.I 1) (s : I) : (arc e s).val ∈ A :=
    A.closedCell_subset_of_mem he ((range_arc e) ▸ mem_range_self s)
  let edge (e : cell C 1) : C(I, Y) :=
    if he : e ∈ A.I 1 then f.comp ⟨fun s ↦ ⟨(arc e s).val, inc e he s⟩, by fun_prop⟩
    else (hj (show Joined (pt (src e)) (pt (dst e)) from ⟨path e⟩)).somePath.toContinuousMap
  have onA (e : cell C 1) (he : e ∈ A.I 1) (s : I) :
      edge e s = f ⟨(arc e s).val, inc e he s⟩ := by
    simp [edge, he]
  have h0 (e : cell C 1) : edge e 0 = v (pt (src e)) := by
    by_cases he : e ∈ A.I 1
    · rw [onA _ he, pt_src]; exact (ha _).symm
    · dsimp only [edge]; rw [dite_eq_right he]
      exact (hj (show Joined (pt (src e)) (pt (dst e)) from ⟨path e⟩)).somePath.source
  have h1 (e : cell C 1) : edge e 1 = v (pt (dst e)) := by
    by_cases he : e ∈ A.I 1
    · rw [onA _ he, pt_dst]; exact (ha _).symm
    · dsimp only [edge]; rw [dite_eq_right he]
      exact (hj (show Joined (pt (src e)) (pt (dst e)) from ⟨path e⟩)).somePath.target
  obtain ⟨F, hv, he⟩ := paste hd (fun i ↦ v (pt i)) edge h0 h1
  refine ⟨F, ?_, ?_⟩
  · intro a
    have mem := (CWComplex.Subcomplex.union_closedCell A).ge a.2
    obtain ⟨n, i, hi⟩ := (show ∃ n, ∃ i : A.I n, a.val ∈ closedCell (C := C) n i.val by
      simpa only [mem_iUnion] using mem)
    match n with
    | 0 =>
      rw [closedCell_zero_eq_singleton] at hi
      have eq : inclusion A.subset_complex a = pt ⟨i.val, mem_univ _⟩ := Subtype.ext hi
      exact (congrArg F eq).trans ((hv _).trans ((congrArg v eq).symm.trans (ha a)))
    | 1 =>
      obtain ⟨s, hs⟩ := (range_arc i.val).symm ▸ hi
      exact (congrArg F (Subtype.ext hs.symm)).trans ((he _ _).trans
        ((onA _ i.property s).trans (congrArg f (Subtype.ext hs))))
    | n + 2 => exact (hd n).false i.val |>.elim
  · intro x; obtain ⟨i | ⟨i, s⟩, rfl⟩ := onto hd x
    · change Joined (F (pt i)) (v (pt i)); rw [hv]
    · have j : Joined (arc i s) (pt (src i)) := (pt_src i).symm ▸
        (show Joined s (0 : I) from
          ⟨⟨⟨Set.Icc.convexComb s 0, by fun_prop⟩, by simp, by simp⟩⟩).map (arc i).continuous
      exact (j.map F.continuous).trans ((hv _).symm ▸ (hj j).symm)

/-- **An extension from a CW subgraph can realize prescribed target components.**
For a map on a subcomplex of a Hausdorff CW graph, prescribe a target path component for
each ambient path component, agreeing with the given map on the subcomplex. There is a
continuous extension with precisely these component values. The prescription is a function
on component sets; it is not required to be continuous and is not merely an existence
condition for a map up to homotopy.

Source: Derived for the retraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 2, p. 86. -/
public theorem Subgraph.realize (A : Subcomplex C) (hd : ∀ n, IsEmpty (cell C (n + 2)))
    {Y : Type*} [TopologicalSpace Y] (f : C(↥A, Y)) (k : ZerothHomotopy C → ZerothHomotopy Y)
    (hk : ∀ a : A, k (.mk (inclusion A.subset_complex a)) = .mk (f a)) :
    ∃ F : C(↥C, Y), (∀ a : A, F (inclusion A.subset_complex a) = f a) ∧
      ∀ x, ZerothHomotopy.mk (F x) = k (.mk x) := by
  classical
  let v (x : C) := if hx : x.val ∈ A then f ⟨x.val, hx⟩
    else (ZerothHomotopy.mk_surjective (k (.mk x))).choose
  have ha (a : A) : v (inclusion A.subset_complex a) = f a := by
    dsimp only [v]; rw [dite_eq_left (show (inclusion A.subset_complex a).val ∈ A from a.2)]
  have val (x : C) : ZerothHomotopy.mk (v x) = k (.mk x) := by
    by_cases h : x.val ∈ A
    · simpa only [v, dite_eq_left h] using (hk ⟨x.val, h⟩).symm
    · simpa only [v, dite_eq_right h] using (ZerothHomotopy.mk_surjective (k (.mk x))).choose_spec
  have hj {x y : C} (h : Joined x y) : Joined (v x) (v y) := by
    apply Quotient.exact (s := pathSetoid Y)
    exact (val x).trans ((congrArg k (ZerothHomotopy.sound h.somePath)).trans (val y).symm)
  obtain ⟨F, hF, join⟩ := extend_from_assignment A hd f v ha hj
  exact ⟨F, hF, fun x ↦ (ZerothHomotopy.sound (join x).somePath).trans (val x)⟩

end Topology.CWComplex

end
