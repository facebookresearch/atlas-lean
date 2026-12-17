/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# B-quartet inference

A cut crossed by a single edge splits four taxa into two pairs precisely when their reduced
blob tree displays that pairing. Restricting to the ancestors of selected leaves preserves
such a cut whenever selected leaves occur on both sides.

## References

* [E. S. Allman, H. Baños, J. D. Mitchell and J. A. Rhodes, *The tree of blobs of a species
  network: identifiability under the coalescent* (Theorem 2)][allman2023treeofblobs].
-/

open Graph Domains.Biology.Phylogenetics.TreeOfBlobs

namespace WantedExt.Biology.BQuartetInferenceWanted

@[expose] public section

/-- The union of the directed root-to-leaf paths ending at taxa in `S`, with directions
forgotten. Edges retain their identities, including parallel edges. -/
def taxonRestrictionGraph {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (S : Set X) : Graph V E :=
  N.toGraph.induce {v | ∃ x ∈ S, Relation.ReflTransGen N.toDigraph.Adj v (N.leaf x)}

/-- The selected leaf's vertex in the reduced tree of blobs of the path union. -/
noncomputable def restrictionTaxonVertex {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (S : Set X) (x : X) (hx : x ∈ S) :
    {B // ((taxonRestrictionGraph N S).treeOfBlobs.neighborSet B).ncard ≠ 2} := by
  let G := taxonRestrictionGraph N S
  have hmem : N.leaf x ∈ V(G) := ⟨x, hx, .refl⟩
  refine ⟨G.blobOf hmem, ?_⟩
  change (G.treeOfBlobs.neighborSet (G.blobOf hmem)).ncard ≠ 2
  have hedge : ∀ e f y z, G.IsLink e (N.leaf x) y →
      G.IsLink f (N.leaf x) z → e = f := by
    intro e f y z he hf
    have het : N.tgt e = N.leaf x := by
      rcases he.1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact False.elim (N.src_ne_leaf x e h)
      · exact h
    have hft : N.tgt f = N.leaf x := by
      rcases hf.1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact False.elim (N.src_ne_leaf x f h)
      · exact h
    obtain ⟨e₀, -, hu⟩ := N.existsUnique_tgt_eq_leaf x
    exact (hu e het).trans (hu f hft).symm
  have hloop : ∀ e, ¬ G.IsLoopAt e (N.leaf x) := by
    intro e he
    rcases he.1 with ⟨h, -⟩ | ⟨h, -⟩
    all_goals exact N.src_ne_leaf x e h
  have h := Graph.subsingleton_neighborSet_treeOfBlobs _ (Graph.mem_blobOf hmem)
    hedge hloop
  have := (Set.ncard_le_one_iff h.finite).2 fun ha hb ↦ h ha hb
  omega

/-- On the four-taxon path union, the reduced tree of blobs is either unresolved, or
resolved with `a` and `e` in different cherries. -/
noncomputable def InducedBOrSeparated {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (a b c e : X) : Prop :=
  let S : Set X := {a, b, c, e}
  let T := (taxonRestrictionGraph N S).treeOfBlobs.suppressDegreeTwo
  let va := restrictionTaxonVertex N S a (by simp [S])
  let vb := restrictionTaxonVertex N S b (by simp [S])
  let vc := restrictionTaxonVertex N S c (by simp [S])
  let ve := restrictionTaxonVertex N S e (by simp [S])
  (¬ DisplaysQuartet T va vb vc ve ∧ ¬ DisplaysQuartet T va vc vb ve ∧
    ¬ DisplaysQuartet T va ve vb vc) ∨
    DisplaysQuartet T va vb vc ve ∨ DisplaysQuartet T va vc vb ve

end

open SimpleGraph

section Suppression

variable {W : Type*} {T : SimpleGraph W}

-- Compress a walk at its retained vertices. Erasing a loop never introduces a new vertex.
private theorem compressWalk {u v : {z // (T.neighborSet z).ncard ≠ 2}} (p : T.Walk u v) :
    ∃ q : T.suppressDegreeTwo.Walk u v, ∀ z ∈ q.support, z.val ∈ p.support := by
  classical
  by_cases heq : u = v
  · subst v
    exact ⟨.nil, by simp⟩
  by_cases h : ∃ w ∈ p.support, w ≠ u.val ∧ w ≠ v.val ∧ (T.neighborSet w).ncard ≠ 2
  · obtain ⟨w, hw, hu, hv, hk⟩ := h
    let z : {i // (T.neighborSet i).ncard ≠ 2} := ⟨w, hk⟩
    obtain ⟨l, hl⟩ := compressWalk (u := u) (v := z) (p.takeUntil w hw)
    obtain ⟨r, hr⟩ := compressWalk (u := z) (v := v) (p.dropUntil w hw)
    refine ⟨l.append r, fun i hi ↦ ?_⟩
    rcases (Walk.mem_support_append_iff l r).mp hi with h | h
    · exact p.support_takeUntil_subset_support hw (hl _ h)
    · exact p.support_dropUntil_subset_support hw (hr _ h)
  · have hadj : T.suppressDegreeTwo.Adj u v := ⟨heq, p.bypass, p.bypass_isPath, by
      intro z hz hu hv
      exact not_not.mp fun hk ↦ h ⟨z, p.support_bypass_subset_support hz, hu, hv, hk⟩⟩
    refine ⟨hadj.toWalk, ?_⟩
    simp [Adj.toWalk, p.start_mem_support, p.end_mem_support]
termination_by p.length
decreasing_by
  all_goals
    classical
    first
    | exact Walk.length_takeUntil_lt_length hw hv
    | exact Walk.length_dropUntil_lt_length hw hu

-- Expansion restores suppressed vertices but no additional retained vertices.
private theorem expandWalk {u v} (q : T.suppressDegreeTwo.Walk u v) :
    ∃ p : T.Walk u.val v.val, ∀ z : {i // (T.neighborSet i).ncard ≠ 2},
      z.val ∈ p.support → z ∈ q.support := by
  induction q with
  | nil => exact ⟨.nil, fun _ hz ↦ List.mem_singleton.mpr (Subtype.ext (List.mem_singleton.mp hz))⟩
  | @cons u v w h q ih =>
    obtain ⟨_, l, _, hl⟩ := h
    obtain ⟨r, hr⟩ := ih
    refine ⟨l.append r, fun z hz ↦ ?_⟩
    rcases (Walk.mem_support_append_iff l r).mp hz with hz | hz
    · by_cases hu : z = u
      · simp [hu]
      by_cases hv : z = v
      · subst z
        exact List.mem_cons_of_mem _ q.start_mem_support
      exact (z.2 (hl _ hz (fun h ↦ hu (Subtype.ext h)) (fun h ↦ hv (Subtype.ext h)))).elim
    · exact List.mem_cons_of_mem _ (hr z hz)

-- At an internal vertex of degree two a path uses both neighbours.
private theorem neighbor_on_path {a b x y : W} {p : T.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) (hd : (T.neighborSet x).ncard = 2)
    (hy : T.Adj x y) : y ∈ p.support := by
  obtain ⟨i, hi, hi'⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain rfl := hi
  have hpos : 0 < i := by by_contra! h; simp_all
  have hlt : i < p.length := lt_of_le_of_ne hi' (by rintro rfl; simp_all)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hl : p.getVert j ∈ T.neighborSet (p.getVert (j+1)) := (p.adj_getVert_succ (by omega)).symm
  have hr : p.getVert (j+2) ∈ T.neighborSet (p.getVert (j+1)) := p.adj_getVert_succ hlt
  have hne : p.getVert j ≠ p.getVert (j+2) := fun he ↦ by
    have := hp.getVert_injOn (x₁ := j) (x₂ := j+2) (by change j ≤ _; omega)
      (by change j+2 ≤ _; omega) he
    omega
  obtain ⟨s, t, -, hst⟩ := Set.ncard_eq_two.mp hd
  change y ∈ T.neighborSet _ at hy
  rw [hst] at hl hr hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl hr hy
  have : y = p.getVert j ∨ y = p.getVert (j+2) := by grind
  rcases this with rfl | rfl <;> exact p.getVert_mem_support _

-- Propagate a predicate along a walk; the step may use membership in the walk.
private theorem alongWalk {a b : W} (p : T.Walk a b) (P : W → Prop) (ha : P a)
    (step : ∀ x ∈ p.support, ∀ y ∈ p.support, T.Adj x y → P x → P y) :
    ∀ y ∈ p.support, P y := by
  induction p with
  | nil => simpa
  | @cons a z b h p ih =>
    have sub : p.support ⊆ a :: p.support := List.subset_cons_self _ _
    have hz := step a (by simp) z (sub p.start_mem_support) h ha
    exact List.forall_mem_cons.mpr ⟨ha, ih hz fun x hx y hy ↦ step x (sub hx) y (sub hy)⟩

private theorem display_suppress_iff {a b c d : {v // (T.neighborSet v).ncard ≠ 2}} :
    DisplaysQuartet T.suppressDegreeTwo a b c d ↔ DisplaysQuartet T a.val b.val c.val d.val := by
  classical
  constructor
  · rintro ⟨p, q, -, -, hd⟩
    obtain ⟨l, hl⟩ := expandWalk p
    obtain ⟨r, hr⟩ := expandWalk q
    let s := r.bypass
    have kept : ∀ x : {v // (T.neighborSet v).ncard ≠ 2}, x.val ∈ l.support → x.val ∉ s.support :=
      fun x hx hx' ↦ hd (hl _ hx) (hr _ (r.support_bypass_subset_support hx'))
    have avoid := alongWalk l (· ∉ s.support) (kept a l.start_mem_support) (by
      intro x _ y hy hxy hx hys
      have hy2 : (T.neighborSet y).ncard = 2 := by
        by_contra hk
        exact kept ⟨y, hk⟩ hy hys
      exact hx (neighbor_on_path r.bypass_isPath hys (fun he ↦ c.2 (he ▸ hy2))
        (fun he ↦ d.2 (he ▸ hy2)) hy2 hxy.symm))
    exact ⟨l.bypass, s, l.bypass_isPath, r.bypass_isPath,
      fun ⦃_⦄ hx ↦ avoid _ (l.support_bypass_subset_support hx)⟩
  · rintro ⟨p, q, -, -, hd⟩
    obtain ⟨l, hl⟩ := compressWalk (u := a) (v := b) p
    obtain ⟨r, hr⟩ := compressWalk (u := c) (v := d) q
    exact ⟨l.bypass, r.bypass, l.bypass_isPath, r.bypass_isPath, fun ⦃_⦄ hx hy ↦
      hd (hl _ (l.support_bypass_subset_support hx)) (hr _ (r.support_bypass_subset_support hy))⟩

end Suppression

-- A split is unoriented: complementing its two colors makes no difference.
private def Pairs {W : Type*} (f : W → Bool) (a b c d : W) : Prop :=
  f a = f b ∧ f c = f d ∧ f a ≠ f c

private def OneBoundary {W : Type*} (T : SimpleGraph W) (f : W → Bool) : Prop :=
  ∀ ⦃u v x y⦄, T.Adj u v → T.Adj x y → f u ≠ f v → f x ≠ f y → f u = f x → u = x

section Boundaries

variable {W : Type*} {T : SimpleGraph W} {f : W → Bool}

private theorem exitOnWalk {a b} (p : T.Walk a b) (h : f a ≠ f b) :
    ∃ x ∈ p.support, ∃ y ∈ p.support, T.Adj x y ∧ f x = f a ∧ f x ≠ f y := by
  induction p with
  | nil => exact (h rfl).elim
  | @cons u v b huv p ih =>
    by_cases hc : f u = f v
    · obtain ⟨x, hx, y, hy, hxy, hxu, hn⟩ := ih (hc ▸ h)
      exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy, hxu.trans hc.symm, hn⟩
    · exact ⟨u, by simp, v, List.mem_cons_of_mem _ p.start_mem_support, huv, rfl, hc⟩

-- A path cannot leave one side of a one-edge cut and then return.
private theorem pathOneSide (hf : OneBoundary T f) {a b} (p : T.Walk a b) (hp : p.IsPath)
    (hab : f a = f b) : ∀ w ∈ p.support, f w = f a := by
  induction p with
  | nil => simp
  | @cons u v b huv p ih =>
    obtain ⟨hp, hu⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have huv' : f u = f v := by
      by_contra h
      obtain ⟨x, hx, y, _, hxy, hxb, hne⟩ := exitOnWalk p.reverse (hab ▸ h)
      obtain rfl := hf huv hxy h hne (hab.trans hxb.symm)
      exact hu (by simpa using hx)
    exact List.forall_mem_cons.mpr ⟨rfl, fun w hw ↦ (ih hp (huv' ▸ hab) w hw).trans huv'.symm⟩

private theorem display_of_pairs (hc : T.Preconnected) (hf : OneBoundary T f) {a b c d}
    (h : Pairs f a b c d) : DisplaysQuartet T a b c d := by
  obtain ⟨p, hp⟩ := hc.exists_isPath a b
  obtain ⟨q, hq⟩ := hc.exists_isPath c d
  exact ⟨p, q, hp, hq, fun ⦃_⦄ hx hy ↦ h.2.2
    ((pathOneSide hf p hp h.1 _ hx).symm.trans (pathOneSide hf q hq h.2.1 _ hy))⟩

-- Two vertex-disjoint paths cannot both cross the same one-edge boundary.
private theorem no_cross_display (hf : OneBoundary T f) {a b c d} (hab : f a ≠ f b)
    (hcd : f c ≠ f d) : ¬ DisplaysQuartet T a b c d := by
  rintro ⟨p, q, -, -, hd⟩
  obtain ⟨u, hu, v, hv, huv, _, hn⟩ := exitOnWalk p hab
  obtain ⟨x, hx, y, hy, hxy, _, hm⟩ := exitOnWalk q hcd
  by_cases he : f u = f x
  · exact hd hu (hf huv hxy hn hm he ▸ hx)
  · have he' : f u = f y := by revert hm he; cases f u <;> cases f x <;> cases f y <;> decide
    exact hd hu (hf huv hxy.symm hn hm.symm he' ▸ hy)

end Boundaries

private def OneCut {V E : Type*} (G : Graph V E) (f : V → Bool) : Prop :=
  ∀ ⦃e e' x y u v⦄, G.IsLink e x y → G.IsLink e' u v → f x ≠ f y → f u ≠ f v → e = e'

section Blobs

variable {V E : Type*} {G : Graph V E} {f : V → Bool}

private theorem bridge_of_cross (hf : OneCut G f) {e x y} (he : G.IsLink e x y)
    (hxy : f x ≠ f y) : G.IsBridge e := by
  refine Graph.isBridge_iff_exists_edgeCut_eq.mpr ⟨{w | f w = f x}, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨u, v, hi, hu, hv⟩ := Graph.mem_edgeCut_iff.mp hi
    exact hf hi he (fun h ↦ hv (h.symm.trans hu)) hxy
  · rintro rfl
    exact Graph.mem_edgeCut_iff.mpr ⟨x, y, he, rfl, hxy.symm⟩

private noncomputable def blobColor (G : Graph V E) (f : V → Bool) (B : {H // G.IsBlob H}) : Bool :=
  f B.2.connected.nonempty.some.val

-- No blob straddles the cut, so its representative gives the color of every vertex in it.
private theorem blobColor_eq (hf : OneCut G f) (B : {H // G.IsBlob H}) {x} (hx : x ∈ V(B.val)) :
    blobColor G f B = f x := by
  apply B.2.vertexSet_subset (S := {w | f w = f x}) hx rfl _ B.2.connected.nonempty.some.property
  intro e he
  obtain ⟨u, v, he, hu, hv⟩ := Graph.mem_edgeCut_iff.mp he
  exact bridge_of_cross hf he (fun h ↦ hv (h.symm.trans hu))

private theorem boundary_blobColor (hf : OneCut G f) :
    OneBoundary G.treeOfBlobs (blobColor G f) := by
  rintro A B C D ⟨_, e, x, y, he, hx, hy⟩ ⟨_, i, u, v, hi, hu, hv⟩ hab hcd hac
  rw [blobColor_eq hf A hx, blobColor_eq hf B hy] at hab
  rw [blobColor_eq hf C hu, blobColor_eq hf D hv] at hcd
  rw [blobColor_eq hf A hx, blobColor_eq hf C hu] at hac
  obtain rfl := hf he hi hab hcd
  rcases he.eq_and_eq_or_eq_and_eq hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Subtype.ext (A.2.eq_of_mem C.2 hx hu)
  · exact (hab hac).elim

-- Project chains of multigraph edges to walks of blobs, omitting steps within one blob.
private theorem blobs_preconnected (hc : G.toSimpleGraph.Preconnected) :
    G.treeOfBlobs.Preconnected := by
  intro A B
  obtain ⟨x, hx⟩ := A.2.connected.nonempty.some
  obtain ⟨y, hy⟩ := B.2.connected.nonempty.some
  have hx' := A.2.le.vertexSet_mono hx
  have hy' := B.2.le.vertexSet_mono hy
  have proj {u v} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (h : Relation.ReflTransGen G.Adj u v) :
      G.treeOfBlobs.Reachable (G.blobOf hu) (G.blobOf hv) := by
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨e, he⟩ := hbc
      apply (ih he.left_mem).trans
      by_cases heq : G.blobOf he.left_mem = G.blobOf hv
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, e, b, c, he, mem_blobOf _, mem_blobOf _⟩
  have ha : A = G.blobOf hx' := Subtype.ext (A.2.eq_blobOf hx)
  have hb : B = G.blobOf hy' := Subtype.ext (B.2.eq_blobOf hy)
  rw [ha, hb]
  exact proj hx' hy' (toSimpleGraph_reachable_iff.mp (hc ⟨x, hx'⟩ ⟨y, hy'⟩))

-- A link between distinct blobs is a bridge; take its defining cut in the multigraph.
private theorem cut_of_blob_adj {A B} (h : G.treeOfBlobs.Adj A B) :
    ∃ f, OneCut G f ∧ blobColor G f A ≠ blobColor G f B := by
  classical
  obtain ⟨hne, e, x, y, he, hx, hy⟩ := h
  have hbr : G.IsBridge e := by
    by_contra hn
    exact hne (Subtype.ext (A.2.eq_of_mem B.2 (A.2.mem_of_isLink hx he hn) hy))
  obtain ⟨S, _, hcut, hxs, hys⟩ := hbr.isEdgeCut_singleton.exists_of_isLink he rfl
  let f (v : V) := decide (v ∈ S)
  have unique {i u v} (hi : G.IsLink i u v) (hn : f u ≠ f v) : i = e := by
    have hmem : i ∈ G.edgeCut S := hi.mem_edgeCut_iff.mpr (by
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp_all [f])
    simpa [hcut] using hmem
  have hf : OneCut G f :=
    fun ⦃_ _ _ _ _ _⦄ hi hj hij hkl ↦ (unique hi hij).trans (unique hj hkl).symm
  exact ⟨f, hf, by rw [blobColor_eq hf A hx, blobColor_eq hf B hy]; simp [f, hxs, hys]⟩

-- The last exit from a path's support leaves a suffix disjoint from that support.
private theorem lastExit {W : Type*} {T : SimpleGraph W} {a b} (p : T.Walk a b) (S : Set W)
    (ha : ∃ w ∈ p.support, w ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y, T.Adj x y ∧ ∃ r : T.Walk y b, ∀ w ∈ r.support, w ∉ S := by
  induction p with
  | nil => simp [hb] at ha
  | @cons u v b h p ih =>
    by_cases ht : ∃ w ∈ p.support, w ∈ S
    · exact ih ht hb
    · have hu : u ∈ S := by simpa [Walk.support_cons, ht] using ha
      exact ⟨u, hu, v, h, p, fun w hw hs ↦ ht ⟨w, hw, hs⟩⟩

private theorem constant_avoiding {W : Type*} {T : SimpleGraph W} {k : W → Bool}
    (hk : OneBoundary T k) {x y} (hxy : T.Adj x y) (h : k x ≠ k y) {a b}
    (p : T.Walk a b) (hx : x ∉ p.support ∨ y ∉ p.support) : ∀ z ∈ p.support, k z = k a := by
  apply alongWalk p (fun z ↦ k z = k a) rfl
  intro u hu v hv huv he
  by_contra hn
  have huv' : k u ≠ k v := fun eq ↦ hn (eq.symm.trans he)
  have hits (x y : W) (hxy : T.Adj x y) (h : k x ≠ k y) : x ∈ p.support := by
    by_cases hxu : k x = k u
    · exact hk hxy huv h huv' hxu ▸ hu
    · have hxv : k x = k v := by revert hxu huv'; cases k x <;> cases k u <;> cases k v <;> decide
      exact hk hxy huv.symm h huv'.symm hxv ▸ hv
  exact hx.elim (· (hits x y hxy h)) (· (hits y x hxy.symm h.symm))

private theorem cut_of_display (hc : G.toSimpleGraph.Preconnected) {a b c d}
    (h : DisplaysQuartet G.treeOfBlobs a b c d) :
    ∃ f, OneCut G f ∧ Pairs (blobColor G f) a b c d := by
  obtain ⟨p, q, -, -, hd⟩ := h
  obtain ⟨r⟩ := blobs_preconnected hc a c
  obtain ⟨x, hx, y, hxy, t, ht⟩ := lastExit r {v | v ∈ p.support}
    ⟨a, r.start_mem_support, p.start_mem_support⟩ (fun h ↦ hd h q.start_mem_support)
  obtain ⟨f, hf, hne⟩ := cut_of_blob_adj hxy
  have k := boundary_blobColor hf
  have hp := constant_avoiding k hxy hne p (.inr (ht y t.start_mem_support))
  have hq := constant_avoiding k hxy hne q (.inl (hd hx))
  have hs := constant_avoiding k hxy hne t (.inl fun hh ↦ ht x hh hx)
  exact ⟨f, hf, (hp _ p.end_mem_support).symm, (hq _ q.end_mem_support).symm,
    fun eq ↦ hne ((hp _ hx).trans (eq.trans (hs _ t.end_mem_support)))⟩

end Blobs

section Network

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

-- An edge cannot bypass the lowest stable ancestor from strictly above it to strictly below it.
private theorem no_bypass_lsa {u v} (huv : N.toDigraph.Adj u v)
    (hu : Relation.TransGen N.toDigraph.Adj u N.lsa) :
    Relation.ReflTransGen N.toDigraph.Adj v N.lsa := by
  obtain ⟨l, hl, he⟩ := List.exists_isChain_cons_of_relationReflTransGen (N.reflTransGen_root u)
  obtain ⟨x, r, hr, hrend⟩ := N.exists_isChain_leaf v
  let p := N.root :: l
  have pend : p.getLast? = some u :=
    (List.getLast?_eq_some_getLast (by simp [p])).trans (congrArg _ he)
  have chain : (p ++ v :: r).IsChain N.toDigraph.Adj := by
    apply List.IsChain.append (show p.IsChain _ from hl) hr
    simpa [pend] using huv
  have last : (p ++ v :: r).getLast? = some (N.leaf x) := by
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_eq_some_getLast (by simp), hrend]
  have hm := N.isLSA_lsa.1 x _ ⟨chain, N.isAcyclic.nodup_of_isChain chain⟩ rfl last
  rcases List.mem_append.mp hm with hm | hm
  · have up := List.IsChain.backwards_cons_induction
      (fun w ↦ Relation.TransGen N.toDigraph.Adj w N.lsa) l hl he (fun _ _ h s ↦ .head h s) hu _ hm
    exact (N.isAcyclic _ up).elim
  · exact List.IsChain.induction (Relation.ReflTransGen N.toDigraph.Adj v) _ hr
      (fun _ _ h s ↦ s.tail h) (fun _ ↦ .refl) _ hm

-- Collapse the part above the LSA, and the LSA itself, onto one chosen child.
private noncomputable def retractVertex (e₀ : E) (v : V) : V := by
  classical
  exact if v ∈ V(N.semidirected.graph) then v else N.tgt e₀

private noncomputable def retractEdge (e : E) : Option E := by
  classical
  exact if N.src e = N.lsa then none else some e

private theorem retract_link (e₀ : E) (h₀ : N.src e₀ = N.lsa) (e : E) :
    retractVertex N e₀ (N.src e) = retractVertex N e₀ (N.tgt e) ∨
    N.semidirected.graph.IsLink (retractEdge N e)
      (retractVertex N e₀ (N.src e)) (retractVertex N e₀ (N.tgt e)) := by
  classical
  have kept (w : V) : w ∈ V(N.semidirected.graph) ↔
      ¬ Relation.TransGen N.toDigraph.Adj w N.lsa ∧ w ≠ N.lsa := by
    rw [N.mem_semidirected_vertexSet]
    simp [show ∃ i, N.src i = N.lsa from ⟨e₀, h₀⟩]
  have hadj : N.toDigraph.Adj (N.src e) (N.tgt e) := ⟨e, rfl, rfl⟩
  by_cases hs : N.src e ∈ V(N.semidirected.graph)
  · have h := (kept _).mp hs
    have ht := (kept (N.tgt e)).mpr ⟨fun ht ↦ h.1 (.head hadj ht), fun ht ↦ h.1 (ht ▸ .single hadj)⟩
    right
    simp only [retractVertex, ite_eq_left hs, ite_eq_left ht, retractEdge, ite_eq_right h.2,
      N.semidirected_isLink_some]
    exact ⟨Or.inl ⟨rfl, rfl⟩, h.1, ((kept _).mp ht).1, h.2, ((kept _).mp ht).2⟩
  · by_cases ht : N.tgt e ∈ V(N.semidirected.graph)
    · have h := (kept _).mp ht
      have he : N.src e = N.lsa := by
        by_contra hn
        have hanc : Relation.TransGen N.toDigraph.Adj (N.src e) N.lsa :=
          Classical.byContradiction fun hh ↦ hs ((kept _).mpr ⟨hh, hn⟩)
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp (no_bypass_lsa N hadj hanc) with hh | hh
        · exact h.2 hh.symm
        · exact h.1 hh
      simp only [retractVertex, ite_eq_right hs, ite_eq_left ht, retractEdge, ite_eq_left he,
        N.semidirected_isLink_none]
      by_cases eq : e₀ = e
      · exact Or.inl (congrArg N.tgt eq)
      · exact Or.inr ⟨e₀, e, eq, h₀, he, rfl, rfl⟩
    · exact Or.inl (by simp [retractVertex, hs, ht])

private theorem retract_isLink {e₀ e x y} (h₀ : N.src e₀ = N.lsa) (h : N.toGraph.IsLink e x y) :
    retractVertex N e₀ x = retractVertex N e₀ y ∨
    N.semidirected.graph.IsLink (retractEdge N e)
      (retractVertex N e₀ x) (retractVertex N e₀ y) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact retract_link N e₀ h₀ e
  · exact (retract_link N e₀ h₀ e).imp Eq.symm Graph.IsLink.symm

private theorem semidirected_preconnected [Nontrivial X] :
    N.semidirected.graph.toSimpleGraph.Preconnected := by
  classical
  obtain ⟨e₀, h₀⟩ := N.exists_src_eq_lsa_iff.mpr inferInstance
  let π := retractVertex N e₀
  have step (x y : V) (h : N.toGraph.Adj x y) :
      Relation.ReflTransGen N.semidirected.graph.Adj (π x) (π y) := by
    obtain ⟨e, he⟩ := h
    rcases retract_isLink N h₀ he with h | h
    · rw [show π x = π y from h]
    · exact .single ⟨_, h⟩
  intro a b
  apply toSimpleGraph_reachable_iff.mpr
  have h := toSimpleGraph_reachable_iff.mp
    (N.connected.preconnected ⟨a.val, trivial⟩ ⟨b.val, trivial⟩)
  have hp : Relation.ReflTransGen N.semidirected.graph.Adj (π a) (π b) :=
    Relation.ReflTransGen.lift' π step _ _ h
  simpa only [π, retractVertex, ite_eq_left a.property, ite_eq_left b.property] using hp

-- The chosen edge collapses. Of the remaining edges, at most one is sent to the new root link.
private theorem extend_cut [Nontrivial X] {f : V → Bool} (hf : OneCut N.semidirected.graph f) :
    ∃ g, OneCut N.toGraph g ∧ ∀ x, g (N.leaf x) = f (N.leaf x) := by
  classical
  obtain ⟨e₀, h₀⟩ := N.exists_src_eq_lsa_iff.mpr inferInstance
  let π := retractVertex N e₀
  have collapsed : π (N.src e₀) = π (N.tgt e₀) := by
    simp [π, retractVertex, h₀, N.mem_semidirected_vertexSet,
      show ∃ i, N.src i = N.lsa from ⟨e₀, h₀⟩]
  have ne₀ {i x y} (hi : N.toGraph.IsLink i x y) (hn : f (π x) ≠ f (π y)) : e₀ ≠ i := by
    rintro rfl
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn (congrArg f collapsed)
    · exact hn (congrArg f collapsed.symm)
  refine ⟨f ∘ π, ?_, fun x ↦ by simp [π, retractVertex, N.leaf_mem_semidirected]⟩
  intro i j u v x y hi hj hn hm
  have img {i x y} (hi : N.toGraph.IsLink i x y) (hn : f (π x) ≠ f (π y)) :=
    (retract_isLink N h₀ hi).resolve_left (fun eq ↦ hn (congrArg f eq))
  have eq := hf (img hi hn) (img hj hm) hn hm
  by_cases h₁ : N.src i = N.lsa <;> by_cases h₂ : N.src j = N.lsa
  · by_contra hne
    have many : 2 < {e | N.src e = N.lsa}.ncard := (Set.two_lt_ncard_iff (Set.toFinite _)).mpr
      ⟨e₀, i, j, h₀, h₁, h₂, ne₀ hi hn, ne₀ hj hm, hne⟩
    exact (N.outdeg_le_two N.lsa).not_gt many
  · simp [retractEdge, h₁, h₂] at eq
  · simp [retractEdge, h₁, h₂] at eq
  · simpa [retractEdge, h₁, h₂] using eq

private theorem restriction_preconnected (S : Set X) :
    (taxonRestrictionGraph N S).toSimpleGraph.Preconnected := by
  let G := taxonRestrictionGraph N S
  have fromRoot (v : V) (hv : v ∈ V(G)) : Relation.ReflTransGen G.Adj N.root v := by
    induction N.reflTransGen_root v with
    | refl => rfl
    | @tail u v _ huv ih =>
      obtain ⟨x, hx, hvx⟩ := hv
      have hu : u ∈ V(G) := ⟨x, hx, .head huv hvx⟩
      obtain ⟨i, hi, hi'⟩ := huv
      exact (ih hu).tail ⟨i, Or.inl ⟨hi, hi'⟩, hu, x, hx, hvx⟩
  intro a b
  exact toSimpleGraph_reachable_iff.mpr ((symm (fromRoot a a.2)).trans (fromRoot b b.2))

-- A resolved quartet of the full network is exactly a two-against-two bridge split.
private theorem display_iff_cut [Nontrivial X] (a b c d : X) :
    DisplaysQuartet N.reducedUnrootedTreeOfBlobs (N.taxonVertex a) (N.taxonVertex b)
      (N.taxonVertex c) (N.taxonVertex d) ↔
    ∃ f, OneCut N.semidirected.graph f ∧ Pairs (f ∘ N.leaf) a b c d := by
  have col (f : V → Bool) (hf : OneCut N.semidirected.graph f) (x : X) :
      blobColor N.semidirected.graph f (N.taxonVertex x).val = f (N.leaf x) :=
    blobColor_eq hf _ (mem_blobOf (N.leaf_mem_semidirected x))
  constructor
  · intro h
    obtain ⟨f, hf, hp⟩ := cut_of_display (semidirected_preconnected N) (display_suppress_iff.mp h)
    exact ⟨f, hf, by simpa only [Pairs, col f hf, Function.comp_apply] using hp⟩
  · rintro ⟨f, hf, hp⟩
    apply display_suppress_iff.mpr
    apply display_of_pairs (blobs_preconnected (semidirected_preconnected N))
      (boundary_blobColor hf)
    simpa only [Pairs, col f hf, Function.comp_apply] using hp

-- Restriction keeps the split if the four selected taxa occupy its two sides in pairs.
private theorem not_induced_of_cut {f : V → Bool} (hf : OneCut N.toGraph f) (a b c e : X)
    (hp : Pairs (f ∘ N.leaf) a e b c) : ¬ InducedBOrSeparated N a b c e := by
  let S : Set X := {a, b, c, e}
  let G := taxonRestrictionGraph N S
  have hf' : OneCut G f := fun ⦃_ _ _ _ _ _⦄ hi hj ↦ hf hi.1 hj.1
  have k := boundary_blobColor hf'
  have col (x : X) (hx : x ∈ S) :
      blobColor G f (restrictionTaxonVertex N S x hx).val = f (N.leaf x) :=
    blobColor_eq hf' _ (mem_blobOf (show N.leaf x ∈ V(G) from ⟨x, hx, .refl⟩))
  change f (N.leaf a) = f (N.leaf e) ∧ f (N.leaf b) = f (N.leaf c) ∧
    f (N.leaf a) ≠ f (N.leaf b) at hp
  obtain ⟨hae, hbc, hab⟩ := hp
  dsimp only [S] at col
  unfold InducedBOrSeparated
  dsimp only
  simp only [display_suppress_iff]
  rintro (⟨_, _, hn⟩ | h | h)
  · apply hn (display_of_pairs (blobs_preconnected (restriction_preconnected N S)) k ?_)
    simp only [Pairs, col]
    exact ⟨hae, hbc, hab⟩
  · apply no_cross_display k _ _ h <;> simp only [col] <;> grind
  · apply no_cross_display k _ _ h <;> simp only [col] <;> grind

private def TwoTwo (a b c d : Bool) : Prop :=
  Pairs id a b c d ∨ Pairs id a c b d ∨ Pairs id a d b c

private theorem unresolved_iff [Nontrivial X] {a b c d : X} (hd : [a, b, c, d].Nodup) :
    N.IsBQuartet a b c d ↔ ∀ f, OneCut N.semidirected.graph f →
      ¬ TwoTwo (f (N.leaf a)) (f (N.leaf b)) (f (N.leaf c)) (f (N.leaf d)) := by
  simp only [RootedBinaryNetwork.IsBQuartet, hd, true_and, display_iff_cut]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩ f hf (hp | hp | hp)
    · exact h₁ ⟨f, hf, hp⟩
    · exact h₂ ⟨f, hf, hp⟩
    · exact h₃ ⟨f, hf, hp⟩
  · intro h
    exact ⟨fun ⟨f, hf, hp⟩ ↦ h f hf (.inl hp), fun ⟨f, hf, hp⟩ ↦ h f hf (.inr (.inl hp)),
      fun ⟨f, hf, hp⟩ ↦ h f hf (.inr (.inr hp))⟩

-- With the two given quartets unresolved, the only possible two-against-two split of
-- any remaining quartet puts a and e together and all three other taxa on the opposite side.
private theorem five_colors : ∀ a b c d e : Bool, ¬ TwoTwo a b c d → ¬ TwoTwo b c d e →
    ¬ (a = e ∧ b = c ∧ b = d ∧ a ≠ b) →
    ¬ TwoTwo a b c e ∧ ¬ TwoTwo a b d e ∧ ¬ TwoTwo a c d e := by
  unfold TwoTwo Pairs
  rintro (_ | _) (_ | _) (_ | _) (_ | _) (_ | _) <;> decide

end Network

/-- For a rooted binary phylogenetic network on at least five taxa, let `a, b, c, d, e`
be distinct. If `{a,b,c,d}` and `{b,c,d,e}` are B-quartets on the original network, and
at least one of `{a,b,c,e}`, `{a,b,d,e}`, `{a,c,d,e}` is a B-quartet or a T-quartet
separating `a` and `e` on its induced four-taxon network, then all three are B-quartets
on the original network. Separation means `ax|ye` or `ay|xe`, excluding `ae|xy`.
The induced condition uses the root-to-selected-leaf path union.

Source: E. S. Allman, H. Baños, J. D. Mitchell and J. A. Rhodes,
"The tree of blobs of a species network: identifiability under the coalescent",
Journal of Mathematical Biology 86 (2023), 10, Theorem 2,
https://doi.org/10.1007/s00285-022-01838-9. -/
public theorem bQuartet_inference {X V E : Type*} [Finite X] [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (a b c d e : X)
    (h_taxa : 5 ≤ Nat.card X) (h_distinct : [a, b, c, d, e].Nodup)
    (h_abcd : N.IsBQuartet a b c d) (h_bcde : N.IsBQuartet b c d e)
    (h_induced : InducedBOrSeparated N a b c e ∨
      InducedBOrSeparated N a b d e ∨ InducedBOrSeparated N a c d e) :
    N.IsBQuartet a b c e ∧ N.IsBQuartet a b d e ∧ N.IsBQuartet a c d e := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have cuts (f : V → Bool) (hf : OneCut N.semidirected.graph f) := by
    let k := f ∘ N.leaf
    have h₁ := (unresolved_iff N h_abcd.1).mp h_abcd f hf
    have h₂ := (unresolved_iff N h_bcde.1).mp h_bcde f hf
    apply five_colors (k a) (k b) (k c) (k d) (k e) h₁ h₂
    rintro ⟨hae, hbc, hbd, hab⟩
    obtain ⟨g, hg, hleaf⟩ := extend_cut N hf
    have contra (x y : X) (hx : k b = k x) (hy : k b = k y) : ¬ InducedBOrSeparated N a x y e := by
      apply not_induced_of_cut N hg
      simp only [Pairs, Function.comp_apply, hleaf]
      exact ⟨hae, hx.symm.trans hy, fun he ↦ hab (he.trans hx.symm)⟩
    exact h_induced.elim (contra b c rfl hbc) fun h ↦
      h.elim (contra b d rfl hbd) (contra c d hbc hbd)
  have distinct := h_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  refine ⟨(unresolved_iff N ?_).mpr fun f hf ↦ (cuts f hf).1,
    (unresolved_iff N ?_).mpr fun f hf ↦ (cuts f hf).2.1,
    (unresolved_iff N ?_).mpr fun f hf ↦ (cuts f hf).2.2⟩ <;> simp_all

end WantedExt.Biology.BQuartetInferenceWanted
