/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Matching.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Chain

/-!
# Odd ears and factor-critical graphs

Ears are recorded by vertex lists with two old ends and a repetition-free, even-sized
interior. The ends may coincide. A single new edge is the case of an empty interior.

For the forward construction, maintain an odd set of built vertices whose complement
has a perfect matching. Pair the outside vertices with one matching and expose the
first outside vertex with a second matching of the host. Following the two matchings
alternately until the built set is reached extracts a simple odd ear and preserves
the paired complement. For the reverse implication, deleting a vertex inside an ear
leaves two chain segments of opposite parities: exactly one old endpoint is needed
to pair both segments. The argument also works when the two old endpoints agree.

`lovasz_iff` uses the library's vertex-deletion definition of factor-criticality.
`walk_of_ear` identifies the records with Mathlib paths and cycles; `build_iff`
verifies a finite exhaustive certificate search and makes no efficiency claim.
-/
namespace SimpleGraph.OddEars
open Finset Function MathlibExt.Combinatorics.Matching.GallaiEdmonds
variable {V : Type*} (G : SimpleGraph V) [DecidableEq V]

private def Fits (s : Finset V) (f : V → V) := ∀ v ∈ s, f v ∈ s ∧ G.Adj v (f v) ∧ f (f v) = v
private def Paired (s : Finset V) := ∃ f, Fits G s f
private def Critical (s : Finset V) := ∀ x ∈ s, Paired G (s.erase x)
omit [DecidableEq V] in
private lemma empty_paired : Paired G ∅ := ⟨id, by simp [Fits]⟩
private lemma pair_paired {a b : V} (e : G.Adj a b) : Paired G {a, b} := by
  refine ⟨fun x => if x = a then b else a, ?_⟩; intro x m
  simp only [mem_insert, mem_singleton] at m
  rcases m with rfl | rfl <;> simp [e, e.symm, e.ne, e.ne.symm]
private lemma paired_union {s t : Finset V} (dis : Disjoint s t) (a : Paired G s)
    (b : Paired G t) : Paired G (s ∪ t) := by
  obtain ⟨f, hf⟩ := a; obtain ⟨g, hg⟩ := b
  refine ⟨fun v => if v ∈ s then f v else g v, ?_⟩; intro x m
  rcases mem_union.mp m with xs | xt
  · have h := hf x xs; simp only [ite_eq_left xs, ite_eq_left h.1]
    exact ⟨mem_union_left _ h.1, h.2⟩
  · have h := hg x xt; have outside := Finset.disjoint_right.mp dis
    simp only [ite_eq_right (outside xt), ite_eq_right (outside h.1)]
    exact ⟨mem_union_right _ h.1, h.2⟩
private lemma fits_erase {s : Finset V} {f : V → V} (h : Fits G s f) {x y : V}
    (xm : x ∈ s) (eq : f x = y) :
    Fits G ((s.erase x).erase y) f := by
  have back := h x xm |>.2.2; rw [eq] at back
  intro z zm; obtain ⟨ny, zx⟩ := mem_erase.mp zm; obtain ⟨nx, mem⟩ := mem_erase.mp zx
  have r := h z mem
  refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, r.1⟩⟩, r.2⟩
  · intro a; exact nx ((r.2.2.symm.trans (congrArg f a)).trans back)
  · intro a; exact ny ((r.2.2.symm.trans (congrArg f a)).trans eq)

private def makePM {W : Type*} (H : SimpleGraph W) (f : W → W) (adj : ∀ x, H.Adj x (f x))
    (inv : Involutive f) : H.Subgraph where
  verts := Set.univ
  Adj x y := f x = y
  adj_sub := by rintro _ _ rfl; exact adj _
  edge_vert := by simp
  symm := ⟨by rintro x _ rfl; exact inv x⟩
private lemma perfect_make {W : Type*} (H : SimpleGraph W) (f : W → W) (adj inv) :
    (makePM H f adj inv).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  exact fun x => ⟨f x, rfl, fun w e => (show f x = w from e).symm⟩
omit [DecidableEq V] in
private lemma paired_set {s : Finset V} {T : Set V} (same : ∀ x, x ∈ s ↔ x ∈ T) :
    Paired G s ↔ ∃ M : (G.induce T).Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨f, h⟩; let F (x : T) : T := ⟨f x.val, (same _).mp (h _ ((same _).mpr x.prop)).1⟩
    exact ⟨_, perfect_make _ F (fun x => (h _ ((same _).mpr x.prop)).2.1)
      (fun x => Subtype.ext (h _ ((same _).mpr x.prop)).2.2)⟩
  · rintro ⟨M, pm⟩; have choice := Subgraph.isPerfectMatching_iff.mp pm
    choose F edge unique using choice
    let f (x : V) := if m : x ∈ T then (F ⟨x, m⟩).val else x
    have atT (x : T) : f x.val = (F x).val := by simp [f, x.prop]
    refine ⟨f, fun x m => ?_⟩; let u : T := ⟨x, (same x).mp m⟩
    rw [atT u, atT (F u)]; exact ⟨(same _).mpr (F u).prop, M.adj_sub (edge u),
      congrArg Subtype.val ((unique _ _ (edge u).symm).symm)⟩
omit [DecidableEq V] in
private lemma paired_even {s : Finset V} (h : Paired G s) : Even s.card := by
  obtain ⟨M, pm⟩ := (paired_set G (T := (s : Set V)) (fun _ => Iff.rfl)).mp h
  simpa using pm.even_card
private lemma crit_iff [Fintype V] : Critical G univ ↔ IsFactorCritical G := by
  have cv (x : V) := paired_set G (s := univ.erase x) (T := ({x}ᶜ : Set V)) (by simp)
  exact ⟨fun h x => (cv x).mp (h x (mem_univ _)), fun h x _ => (cv x).mpr (h x)⟩

-- Pair consecutive vertices of any simple even-sized chain.
private lemma pair_list (l : List V) (nd : l.Nodup) (ch : l.IsChain G.Adj) (ev : Even l.length) :
    Paired G l.toFinset := by
  cases l with
  | nil => exact empty_paired G
  | cons x xs => cases xs with
    | nil => simp at ev
    | cons y t =>
      obtain ⟨n, hn⟩ := ev; have et : Even t.length := ⟨n - 1, by simp at hn; omega⟩
      have p := pair_list t (nd.of_cons.of_cons) (List.isChain_cons_cons.mp ch).2.tail et
      have dis : Disjoint ({x, y} : Finset V) t.toFinset := by
        apply Finset.disjoint_left.mpr; intro v m vm; simp only [mem_insert, mem_singleton] at m
        rcases m with rfl | rfl
        · exact nd.notMem (List.mem_cons_of_mem _ (List.mem_toFinset.mp vm))
        exact nd.of_cons.notMem (List.mem_toFinset.mp vm)
      simpa [Finset.insert_union] using paired_union G dis
        (pair_paired G (List.isChain_cons_cons.mp ch).1) p
termination_by l.length

/-- **Odd ear record.** The two endpoints are already present. An even-length
list of new internal vertices gives an odd number of edges. The start and finish can
be equal, in which case a valid nontrivial ear is a circuit meeting the old graph once.

Source: Nanao Kita, [*Constructive Characterization of Critical Bipartite Grafts*, §2.2, p. 5 and Definition 5.1, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=5), round ears specialized to simple graphs. -/
public abbrev Ear (V : Type*) := V × List V × V

/-- **Unordered edges traversed by a vertex list.** Each consecutive pair contributes
its undirected edge. The edge set is used to enforce freshness and full graph coverage.

Source: Kita, [§2.2, p. 5](https://arxiv.org/pdf/2105.11167v2#page=5); the traversal encoding is derived here. -/
@[expose] public def edges : List V → Finset (Sym2 V)
  | a :: b :: l => insert s(a, b) (edges (b :: l))
  | _ => ∅

/-- **Admissibility of one odd ear.** In the word `a :: interior ++ [b]` successive
vertices must be adjacent, interiors are fresh and distinct, and every edge is new.
One-edge ears are allowed only for missing edges; in a simple graph the chain test
rules out a length-one closed ear.

Source: Kita, [§2.2, p. 5 and Definition 5.1, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=7). -/
@[expose] public def Admissible (S : Finset V) (F : Finset (Sym2 V)) (d : Ear V) :=
  d.1 ∈ S ∧ d.2.2 ∈ S ∧ d.2.1.Nodup ∧ Even d.2.1.length ∧ (∀ x ∈ d.2.1, x ∉ S) ∧
    (d.1 :: (d.2.1 ++ [d.2.2])).IsChain G.Adj ∧ Disjoint (edges (d.1 :: (d.2.1 ++ [d.2.2]))) F

-- Form the matching for the extended prefix after deleting an internal vertex.
-- The two resulting chain segments have opposite internal parities and thus exactly
-- one old endpoint is required. This works also for equal endpoints.
private lemma preserve {S F d} (crit : Critical G S) (ok : Admissible G S F d) :
    Critical G (S ∪ d.2.1.toFinset) := by
  obtain ⟨a, l, b⟩ := d; obtain ⟨as_, bs, nd, ev, fresh, ch, _⟩ := ok
  change a ∈ S at as_; change b ∈ S at bs; change l.Nodup at nd; change Even l.length at ev
  change ∀ x ∈ l, x ∉ S at fresh; change (a :: (l ++ [b])).IsChain G.Adj at ch
  have dis : Disjoint S l.toFinset :=
    Finset.disjoint_right.mpr (fun _ m => fresh _ (List.mem_toFinset.mp m))
  intro x xm; change x ∈ S ∪ l.toFinset at xm; change Paired G ((S ∪ l.toFinset).erase x)
  rcases mem_union.mp xm with xs | xl
  · have e : (S ∪ l.toFinset).erase x = S.erase x ∪ l.toFinset := by
      ext z; simp only [mem_erase, mem_union]; grind only [Finset.disjoint_left.mp dis xs]
    rw [e]; exact paired_union G (dis.mono_left (erase_subset ..)) (crit x xs)
      (pair_list G l nd ch.tail.left_of_append ev)
  · obtain ⟨p, q, eq⟩ := List.append_of_mem (List.mem_toFinset.mp xl); subst l
    simp only [List.nodup_append, List.nodup_cons] at nd
    have chain : ((a :: p) ++ x :: (q ++ [b])).IsChain G.Adj := by simpa using ch
    have pre := chain.left_of_append
    have suf := chain.right_of_append.tail
    have fP (y) (m : y ∈ p) := fresh y (List.mem_append_left _ m)
    have fQ (y) (m : y ∈ q) := fresh y (List.mem_append_right _ (List.mem_cons_of_mem _ m))
    have xp : x ∉ p := fun m => nd.2.2 x m x (by simp) rfl
    have pq : Disjoint p.toFinset q.toFinset := Finset.disjoint_left.mpr fun z mp mq =>
      nd.2.2 z (List.mem_toFinset.mp mp) z (List.mem_cons_of_mem _ (List.mem_toFinset.mp mq)) rfl
    have pools : (S ∪ (p ++ x :: q).toFinset).erase x = S ∪ p.toFinset ∪ q.toFinset := by
      ext v; simp only [mem_erase, mem_union, List.mem_toFinset, List.mem_append, List.mem_cons]
      grind only [fresh x (by simp), nd.2.1.1]
    rw [pools]; obtain ⟨k, hk⟩ := ev; simp only [List.length_append, List.length_cons] at hk
    by_cases pe : Even p.length
    · obtain ⟨j, hj⟩ := pe
      have eq : S ∪ p.toFinset ∪ q.toFinset = (S.erase b ∪ p.toFinset) ∪ (q ++ [b]).toFinset := by
        ext; simp only [mem_union, mem_erase, List.mem_toFinset, List.mem_append,
          List.mem_singleton]
        grind only
      rw [eq]; apply paired_union G
      · apply Finset.disjoint_left.mpr; intro z m n
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at n
        rcases mem_union.mp m with s | p <;> rcases n with n | rfl
        · exact fQ z n (mem_of_mem_erase s)
        · exact (mem_erase.mp s).1 rfl
        · exact Finset.disjoint_left.mp pq p (List.mem_toFinset.mpr n)
        · exact fP _ (List.mem_toFinset.mp p) bs
      · apply paired_union G _ (crit b bs) (pair_list G p nd.1 pre.tail ⟨j, hj⟩)
        exact Finset.disjoint_left.mpr fun z m n =>
          fP z (List.mem_toFinset.mp n) (mem_of_mem_erase m)
      · apply pair_list G _ _ suf ⟨k - j, by simp; omega⟩
        exact List.nodup_append.mpr ⟨nd.2.1.2, by simp,
          fun z m w wm e => fQ z m (e ▸ ((List.mem_singleton.mp wm) ▸ bs))⟩
    · have qo : Even q.length := ⟨k - (p.length + 1) / 2, by rw [Nat.even_iff] at pe; omega⟩
      have eq : S ∪ p.toFinset ∪ q.toFinset = (S.erase a ∪ (a :: p).toFinset) ∪ q.toFinset := by
        ext; simp only [mem_union, mem_erase, List.mem_toFinset, List.mem_cons]; grind only
      rw [eq]; apply paired_union G
      · apply Finset.disjoint_left.mpr; intro z m n; rcases mem_union.mp m with s | p
        · exact fQ z (List.mem_toFinset.mp n) (mem_of_mem_erase s)
        · rcases List.mem_cons.mp (List.mem_toFinset.mp p) with rfl | m
          · exact fQ _ (List.mem_toFinset.mp n) as_
          · exact Finset.disjoint_left.mp pq (List.mem_toFinset.mpr m) n
      · refine paired_union G ?_ (crit a as_) ?_
        · apply Finset.disjoint_left.mpr; intro z m n
          rcases List.mem_cons.mp (List.mem_toFinset.mp n) with rfl | n
          · exact (mem_erase.mp m).1 rfl
          · exact fP z n (mem_of_mem_erase m)
        · have len : Even (a :: p).length := ⟨(p.length + 1) / 2, by
            simp; rw [Nat.even_iff] at pe; omega⟩
          exact pair_list G _ (List.nodup_cons.mpr ⟨fun m => fP _ m as_, nd.1⟩) pre len
      · exact pair_list G _ nd.2.1.2 suf.left_of_append qo

-- One matching pairs U; another pairs S ∪ (U−x). Start at x, follow an edge
-- of the first matching to y, then an edge of the second matching to z. Until z
-- reaches S, the pair x,y can be removed permanently. This forces termination,
-- produces a simple ear and leaves a perfectly paired complement.
private lemma alternating (U : Finset V) (S : Finset V) (dis : Disjoint S U) (x : V) (xm : x ∈ U)
    (m : Paired G U) (n : Paired G (S ∪ U.erase x)) : ∃ b ∈ S, ∃ t : List V,
      (x :: t).Nodup ∧ Even (x :: t).length ∧ (∀ v ∈ x :: t, v ∈ U) ∧
      (x :: (t ++ [b])).IsChain G.Adj ∧ Paired G (U \ (x :: t).toFinset) := by
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    obtain ⟨f, h⟩ := m; obtain ⟨g, k⟩ := n; let y := f x; have hy := h x xm
    have xy : x ≠ y := hy.2.1.ne
    have yw : y ∈ S ∪ U.erase x := mem_union_right _ (mem_erase.mpr ⟨xy.symm, hy.1⟩)
    let z := g y; have hz := k y yw; have yz : y ≠ z := hz.2.1.ne
    let R := (U.erase x).erase y
    have rf : Fits G R f := fits_erase G h xm rfl
    have subset : R ⊆ U := (erase_subset ..).trans (erase_subset ..)
    have short : R ⊂ U := Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset xm)
    have old (v) (r : v ∈ R) : v ≠ y ∧ v ≠ x :=
      ⟨(mem_erase.mp r).1, (mem_erase.mp (mem_erase.mp r).2).1⟩
    have inside (v) (vm : v ∈ [x, y]) : v ∈ U := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at vm
      rcases vm with rfl | rfl
      · exact xm
      · exact hy.1
    by_cases zs : z ∈ S
    · refine ⟨z, zs, [y], by simp [xy], even_two, inside, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hy.2.1, List.isChain_cons_cons.mpr ⟨hz.2.1, by simp⟩⟩
      · have eq : U \ [x, y].toFinset = R := by ext; simp [R, and_comm, and_left_comm, and_assoc]
        exact eq ▸ (show Paired G R from ⟨f, rf⟩)
    · have zu := (mem_union.mp hz.1).resolve_left zs
      have zr : z ∈ R := mem_erase.mpr ⟨yz.symm, zu⟩
      have ys : y ∉ S := Finset.disjoint_right.mp dis hy.1
      have eq : S ∪ R.erase z = ((S ∪ U.erase x).erase y).erase z := by
        ext v; simp only [R, mem_erase, mem_union]; grind only
      have next : Paired G (S ∪ R.erase z) := eq ▸ (show Paired G _ from ⟨g, fits_erase G k yw rfl⟩)
      obtain ⟨b, bs, t, nd, ev, inc, path, remaining⟩ := ih R short (dis.mono_right subset)
        z zr ⟨f, rf⟩ next
      have fx : x ∉ z :: t := fun e => (old _ (inc _ e)).2 rfl
      have fy : y ∉ z :: t := fun e => (old _ (inc _ e)).1 rfl
      have distinct := (show (x :: y :: z :: t).Nodup from List.nodup_cons.mpr
        ⟨by simp [xy, fx], List.nodup_cons.mpr ⟨fy, nd⟩⟩)
      refine ⟨b, bs, y :: z :: t, distinct, ?_, ?_, ?_, ?_⟩
      · obtain ⟨j, l⟩ := ev; exact ⟨j + 1, by simp only [List.length_cons] at l ⊢; omega⟩
      · intro w m; rcases List.mem_cons.mp m with rfl | m; · exact xm
        rcases List.mem_cons.mp m with rfl | m; · exact hy.1
        exact subset (inc _ m)
      · exact List.isChain_cons_cons.mpr ⟨hy.2.1, List.isChain_cons_cons.mpr ⟨hz.2.1, path⟩⟩
      · have eq : U \ (x :: y :: z :: t).toFinset = R \ (z :: t).toFinset := by
          ext; simp only [R, mem_sdiff, mem_erase, List.mem_toFinset, List.mem_cons]; tauto
        rw [eq]; exact remaining

private lemma attach [Fintype V] (fc : Critical G univ) {S : Finset V} (odd : Odd S.card)
    (notall : S ≠ univ) :
    ∃ a ∈ S, ∃ x ∉ S, G.Adj a x := by
  classical
  obtain ⟨x, out⟩ : ∃ x, x ∉ S := by simpa [Finset.eq_univ_iff_forall] using notall
  obtain ⟨f, h⟩ := fc x (mem_univ _); by_contra! no; apply Nat.not_even_iff_odd.mpr odd
  apply paired_even G; refine ⟨f, ?_⟩; intro v vm
  have m : v ∈ univ.erase x := mem_erase.mpr ⟨fun e => out (e ▸ vm), mem_univ _⟩
  have r := h v m; exact ⟨by by_contra n; exact no v vm (f v) n r.2.1, r.2⟩

private lemma extend_nice [Fintype V] (fc : Critical G univ) {S : Finset V} (odd : Odd S.card)
    (outside : Paired G (univ \ S)) (notall : S ≠ univ) : ∃ (a b : V) (l : List V),
    a ∈ S ∧ b ∈ S ∧ l ≠ [] ∧ l.Nodup ∧ Even l.length ∧ (∀ v ∈ l, v ∉ S) ∧
    (a :: (l ++ [b])).IsChain G.Adj ∧ Paired G (univ \ (S ∪ l.toFinset)) := by
  obtain ⟨a, am, x, out, edge⟩ := attach G fc odd notall
  let U := univ \ S
  have dis : Disjoint S U := Finset.disjoint_left.mpr fun _ sm um => (mem_sdiff.mp um).2 sm
  have sx : S ∪ U.erase x = univ.erase x := by
    ext; simp only [U, mem_union, mem_sdiff, mem_univ, true_and, mem_erase]; grind only
  have xm : x ∈ U := mem_sdiff.mpr ⟨mem_univ _, out⟩
  obtain ⟨b, bm, t, nd, ev, inc, path, rem⟩ := alternating G U S dis x xm
    outside (sx ▸ fc x (mem_univ _))
  refine ⟨a, b, x :: t, am, bm, List.cons_ne_nil x t, nd, ev, fun w m => (mem_sdiff.mp (inc w m)).2,
    List.isChain_cons_cons.mpr ⟨edge, path⟩, ?_⟩
  have eq : univ \ (S ∪ (x :: t).toFinset) = U \ (x :: t).toFinset := by
    ext; simp [U, not_or]; tauto
  exact eq ▸ rem

private lemma endpoints {l : List V} (ch : l.IsChain G.Adj) {e : Sym2 V} (m : e ∈ edges l) :
    ∃ u ∈ l, ∃ v ∈ l, e = s(u, v) ∧ G.Adj u v := by
  cases l with
  | nil => simp [edges] at m
  | cons x l => cases l with
    | nil => simp [edges] at m
    | cons y ys =>
      rcases mem_insert.mp m with rfl | m
      · exact ⟨x, by simp, y, by simp, rfl, (List.isChain_cons_cons.mp ch).1⟩
      · obtain ⟨u, um, v, vm, eq, adj⟩ := endpoints (l := y :: ys) ch.tail m
        exact ⟨u, List.mem_cons_of_mem _ um, v, List.mem_cons_of_mem _ vm, eq, adj⟩
termination_by l.length
private lemma touches (a b : V) (l : List V) (non : l ≠ []) {e : Sym2 V}
    (m : e ∈ edges (a :: (l ++ [b]))) :
    ∃ v ∈ l, v ∈ e := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    rcases mem_insert.mp m with rfl | m; · exact ⟨x, by simp, Sym2.mem_mk_right ..⟩
    cases xs with
    | nil =>
      have eq : e = s(x, b) := by simpa [edges] using m
      exact ⟨x, by simp, eq ▸ Sym2.mem_mk_left ..⟩
    | cons y ys => obtain ⟨v, vm, em⟩ := touches x b (y :: ys) (List.cons_ne_nil y ys) m
                   exact ⟨v, List.mem_cons_of_mem _ vm, em⟩
termination_by l.length

/-- **Test a proposed odd ear.** This finite verifier checks old endpoints, even
interior size, simplicity, adjacency and edge freshness. A certificate never gets to
declare its own parity or path validity.

Source: Kita, [§2.2, p. 5 and Definition 5.1, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=5); verifier derived here. -/
@[expose] public def checkEar [DecidableRel G.Adj] (S : Finset V) (F : Finset (Sym2 V))
    (d : Ear V) : Bool :=
  @decide (Admissible G S F d) (by unfold Admissible; infer_instance)
private lemma checkEar_iff [DecidableRel G.Adj] {S F d} :
    checkEar G S F d = true ↔ Admissible G S F d := by simp [checkEar]

/-- **Replay an odd-ear certificate.** Each ear consumes its new edges and internal
vertices. The final test is equality with *both* the vertex set and the edge set of the
host; a spanning factor-critical subgraph alone does not pass.

Source: Kita, [§5, Definition 5.1 and Theorem 5.2, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=7); the finite replay interface is derived here. -/
@[expose] public def replay [Fintype V] [DecidableRel G.Adj] (S : Finset V) (F : Finset (Sym2 V)) :
    List (Ear V) → Bool
  | [] => decide (S = univ ∧ F = G.edgeFinset)
  | d :: ds => checkEar G S F d &&
      replay (S ∪ d.2.1.toFinset) (F ∪ edges (d.1 :: (d.2.1 ++ [d.2.2]))) ds

/-- **Odd-ear decomposition from a designated root.** Starting with the singleton
root and no edges, finitely many valid odd ears build the entire graph. This includes
the singleton graph, whose empty certificate suffices, and closed ears at articulation
vertices, not just open ears with distinct ends.

Source: Kita, [§5, Definition 5.1 and Theorem 5.2, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=7). -/
@[expose] public def HasDecomposition [Fintype V] [DecidableRel G.Adj] (r : V) :=
  ∃ ds, replay G {r} ∅ ds = true

private lemma replay_forward [Fintype V] [DecidableRel G.Adj] (S F ds)
    (ok : replay G S F ds = true) (c : Critical G S) : IsFactorCritical G := by
  induction ds generalizing S F with
  | nil => have full : S = univ ∧ F = G.edgeFinset := by simpa [replay] using ok
           exact (crit_iff G).mp (full.1 ▸ c)
  | cons d ds ih =>
    rw [replay, Bool.and_eq_true, checkEar_iff] at ok
    exact ih _ _ ok.2 (preserve G c ok.1)

-- Once all vertices are present, insert the remaining graph edges one at a time.
private lemma finish [Fintype V] [DecidableRel G.Adj] (F : Finset (Sym2 V))
    (sub : F ⊆ G.edgeFinset) :
    ∃ ds, replay G univ F ds = true := by
  classical
  by_cases eq : F = G.edgeFinset; · exact ⟨[], by simp [replay, eq]⟩
  obtain ⟨e, mem, no⟩ : ∃ e ∈ G.edgeFinset, e ∉ F := by
    by_contra! h; exact eq (Subset.antisymm sub h)
  induction e using Sym2.inductionOn with | _ u v =>
    have edge : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp mem)
    let d : Ear V := (u, [], v)
    have good : Admissible G univ F d := by simp [Admissible, d, edges, edge, no]
    have incl : insert s(u, v) F ⊆ G.edgeFinset := insert_subset mem sub
    obtain ⟨ds, h⟩ := finish (insert s(u, v) F) incl
    refine ⟨d :: ds, ?_⟩; rw [replay, Bool.and_eq_true, checkEar_iff]
    exact ⟨good, by simpa [d, edges] using h⟩
termination_by G.edgeFinset.card - F.card
decreasing_by
  have inc := card_lt_card (ssubset_of_subset_of_ne sub eq)
  rw [card_insert_of_notMem no]; omega

private lemma extend_plan [Fintype V] [DecidableRel G.Adj] (fc : Critical G univ)
    (S : Finset V) (F : Finset (Sym2 V))
    (legal : F ⊆ G.edgeFinset) (onS : ∀ e ∈ F, ∀ v ∈ e, v ∈ S) (odd : Odd S.card)
    (free : Paired G (univ \ S)) :
    ∃ ds, replay G S F ds = true := by
  classical
  by_cases full : S = univ; · subst S; exact finish G F legal
  obtain ⟨a, b, l, am, bm, non, nd, ev, fresh, ch, rem⟩ := extend_nice G fc odd free full
  let d : Ear V := (a, l, b); let K := edges (a :: (l ++ [b])); let S' := S ∪ l.toFinset
  have dis : Disjoint S l.toFinset :=
    Finset.disjoint_right.mpr fun _ m => fresh _ (List.mem_toFinset.mp m)
  have count : S'.card = S.card + l.length :=
    (card_union_of_disjoint dis).trans (by rw [List.toFinset_card_of_nodup nd])
  have ok : Admissible G S F d := by
    refine ⟨am, bm, nd, ev, fresh, ch, Finset.disjoint_left.mpr ?_⟩; intro e m t
    obtain ⟨x, xm, xe⟩ := touches a b l non m; exact fresh x xm (onS e t x xe)
  have subset : F ∪ K ⊆ G.edgeFinset := by
    apply union_subset legal; intro e m; obtain ⟨u, _, v, _, rfl, uv⟩ := endpoints G ch m
    exact G.mem_edgeFinset.mpr uv
  have inS {x : V} (m : x ∈ a :: (l ++ [b])) : x ∈ S' := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
    rcases m with rfl | inl | rfl
    · exact mem_union_left _ am
    · exact mem_union_right _ (List.mem_toFinset.mpr inl)
    · exact mem_union_left _ bm
  have endpoint (e) (m : e ∈ F ∪ K) (x) (xm : x ∈ e) : x ∈ S' := by
    rcases mem_union.mp m with old | new
    · exact mem_union_left _ (onS e old x xm)
    · obtain ⟨u, um, v, vm, rfl, _⟩ := endpoints G ch new
      exact (Sym2.mem_iff.mp xm).elim (fun e => e ▸ inS um) (fun e => e ▸ inS vm)
  have stepOdd : Odd S'.card := by rw [count]; exact odd.add_even ev
  have less : Fintype.card V - S'.card < Fintype.card V - S.card := by
    have positive := List.length_pos_iff.mpr non; have := card_le_univ S'; omega
  obtain ⟨ds, works⟩ := extend_plan fc S' (F ∪ K) subset endpoint stepOdd rem
  exact ⟨d :: ds, by rw [replay, Bool.and_eq_true, checkEar_iff]; exact ⟨ok, works⟩⟩
termination_by Fintype.card V - S.card

/-- **Lovász's odd-ear characterization from any root.** A finite simple graph is
factor-critical exactly when all of it can be built from any prescribed vertex by
odd ears (the ends need not be distinct). Factor-criticality is the existing library
predicate: deleting each vertex leaves a perfect matching of the induced graph.

Source: L. Lovász, *A note on factor-critical graphs* (1972) (not read; unverified); Kita, [§5, Definition 5.1 and Theorem 5.2, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=7). -/
public theorem lovasz_iff [Fintype V] [DecidableRel G.Adj] (r : V) :
    IsFactorCritical G ↔ HasDecomposition G r := by
  constructor
  · intro fc; have c := (crit_iff G).mpr fc
    apply extend_plan G c {r} ∅ (by simp) (by simp) (by simp)
    have eq : univ \ ({r} : Finset V) = univ.erase r := by ext; simp
    exact eq ▸ c r (mem_univ _)
  · rintro ⟨ds, ok⟩; apply replay_forward G _ _ ds ok; intro x xm; obtain rfl := mem_singleton.mp xm
    simpa using empty_paired G

private def walk (a b : V) (l : List V) (ch : (a :: (l ++ [b])).IsChain G.Adj) : G.Walk a b :=
  match l with
  | [] => (List.isChain_cons_cons.mp ch).1.toWalk
  | x :: t => (walk x b t ch.tail).cons (List.isChain_cons_cons.mp ch).1
omit [DecidableEq V] in
private lemma walk_support (a b : V) (l : List V) (ch) :
    (walk G a b l ch).support = a :: (l ++ [b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih => exact congrArg (List.cons a) (ih x ch.tail)
private lemma walk_edges (a b : V) (l : List V) (ch) :
    (walk G a b l ch).edges.toFinset = edges (a :: (l ++ [b])) := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih =>
    simp only [walk, Walk.edges_cons, List.toFinset_cons, List.cons_append, edges]
    rw [ih x ch.tail]
omit [DecidableEq V] in
private lemma walk_len (a b : V) (l : List V) (ch) : (walk G a b l ch).length = l.length + 1 := by
  have h := (walk G a b l ch).length_support; rw [walk_support] at h; simpa using h.symm
omit [DecidableEq V] in
private lemma is_path {a b : V} {l : List V} (ch) (nd : l.Nodup) (am : a ∉ l)
    (bm : b ∉ l) (ne : a ≠ b) :
    (walk G a b l ch).IsPath := by
  apply Walk.IsPath.mk'; rw [walk_support]; apply List.nodup_cons.mpr
  refine ⟨by simp [am, ne], List.nodup_append.mpr ⟨nd, by simp, ?_⟩⟩
  intro x m y ym e; exact bm ((e.trans (List.mem_singleton.mp ym)) ▸ m)
omit [DecidableEq V] in
private lemma is_cycle {a : V} {l : List V} (ch) (nd : l.Nodup) (am : a ∉ l) (ev : Even l.length) :
    (walk G a a l ch).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  have pos : l ≠ [] := by rintro rfl; exact G.loopless.irrefl a (List.isChain_cons_cons.mp ch).1
  have two : 2 ≤ l.length := by obtain ⟨k, eq⟩ := ev; have := List.length_pos_iff.mpr pos; omega
  refine ⟨Walk.IsPath.mk' ?_, by rw [walk_len]; omega⟩
  have nn : ¬(walk G a a l ch).Nil := Walk.not_nil_iff_lt_length.mpr (by rw [walk_len]; omega)
  rw [Walk.support_tail_of_not_nil _ nn, walk_support, List.tail_cons]
  apply List.nodup_append.mpr; refine ⟨nd, by simp, ?_⟩
  intro x m y ym e; exact am ((e.trans (List.mem_singleton.mp ym)) ▸ m)

/-- **Each ear is an odd path or circuit in the library's walk sense.** With distinct
ends it is a simple path; when the ends agree it is a genuine simple cycle (of length
at least three). The edge set in the certificate is precisely the one traversed by this
walk. A closed walk going out and back on one edge is not an odd ear.

Source: Kita, [§2.2, p. 5 and §5, Definition 5.1, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=5), paths and circuits as round ears. -/
public theorem walk_of_ear {S F} {a b : V} {l : List V} (ok : Admissible G S F (a, l, b)) :
    ∃ w : G.Walk a b, w.support = a :: (l ++ [b]) ∧ w.length = l.length + 1 ∧ Odd w.length ∧
      w.edges.toFinset = edges (a :: (l ++ [b])) ∧ w.IsTrail ∧ (a ≠ b → w.IsPath) ∧
      ∀ h : b = a, (w.copy rfl h).IsCycle := by
  obtain ⟨ha, hb, nd, ev, fresh, ch, _⟩ := ok
  have am : a ∉ l := fun m => fresh a m ha; have bm : b ∉ l := fun m => fresh b m hb
  refine ⟨walk G a b l ch, walk_support .., walk_len .., ?_, walk_edges .., ?_,
    is_path G _ nd am bm, ?_⟩
  · obtain ⟨k, eq⟩ := ev; rw [walk_len]; exact ⟨k, by change l.length = k + k at eq; omega⟩
  · by_cases e : a = b
    · subst b; exact (is_cycle G ch nd am ev).isTrail
    · exact (is_path G ch nd am bm e).isTrail
  · rintro rfl; simpa using is_cycle G ch nd am ev

private lemma step_count {S F} {a b : V} {l : List V} (ok : Admissible G S F (a, l, b)) :
    (S ∪ l.toFinset).card = S.card + l.length ∧
      (F ∪ edges (a :: (l ++ [b]))).card = F.card + l.length + 1 := by
  obtain ⟨w, _, len, _, e, tr, _, _⟩ := walk_of_ear G ok
  obtain ⟨_, _, nd, _, fresh, _, dis⟩ := ok
  have ds : Disjoint S l.toFinset :=
    Finset.disjoint_right.mpr fun x m => fresh x (List.mem_toFinset.mp m)
  have nv := card_union_of_disjoint ds; rw [List.toFinset_card_of_nodup nd] at nv
  have ne := card_union_of_disjoint dis.symm
  change (F ∪ edges (a :: (l ++ [b]))).card = F.card + (edges (a :: (l ++ [b]))).card at ne
  have num : (edges (a :: (l ++ [b]))).card = l.length + 1 := by
    rw [← e, List.toFinset_card_of_nodup tr.edges_nodup, Walk.length_edges, len]
  rw [num] at ne
  exact ⟨nv, by omega⟩

private lemma total_count [Fintype V] [DecidableRel G.Adj] (S F ds) (ok : replay G S F ds = true) :
    Fintype.card V + F.card + ds.length = G.edgeFinset.card + S.card := by
  induction ds generalizing S F with
  | nil => have full : S = univ ∧ F = G.edgeFinset := by simpa [replay] using ok
           simp [full.1, full.2, add_comm]
  | cons d ds ih =>
    obtain ⟨a, l, b⟩ := d; rw [replay, Bool.and_eq_true, checkEar_iff] at ok
    have counts := step_count G ok.1; have h := ih _ _ ok.2
    change Fintype.card V + (F ∪ edges (a :: (l ++ [b]))).card + ds.length =
      G.edgeFinset.card + (S ∪ l.toFinset).card at h
    rw [counts.1, counts.2] at h; simp only [List.length_cons]; omega

/-- **The number of ears is fixed.** Each odd ear introduces one more edge than
vertex, including a length-one ear with no internal vertices. Consequently all complete
certificates from a single vertex have cycle-rank length `|E|−|V|+1`.

Source: Y. Benchetrit and A. Sebő, [*Ear-decompositions and the complexity of the matching polytope*, §3.1, Theorem 3.2 and following paragraph, p. 13](https://arxiv.org/pdf/1509.05586v1#page=13), the count for 2-connected graphs; here it includes closed ears at cut vertices. -/
public theorem count_ears [Fintype V] [DecidableRel G.Adj] (r : V) {ds}
    (ok : replay G {r} ∅ ds = true) :
    Fintype.card V + ds.length = G.edgeFinset.card + 1 := by simpa using total_count G _ _ _ ok

/-- **Extension of a partially built nice subgraph.** Suppose an odd vertex set has
an already constructed set of edges on it and the complementary vertices have a perfect
pairing. In a factor-critical host this prefix can be completed, without replacing any
of its edges. The matching on the complement guarantees the alternating search can
stop at the prefix with a new odd ear and still leave a paired complement.

Source: Kita, [§5, Theorem 5.2 and Proposition 5.4, p. 7](https://arxiv.org/pdf/2105.11167v2#page=7) for odd ears and alternating paths; this extension statement is derived here. -/
public theorem complete_prefix [Fintype V] [DecidableRel G.Adj] (fc : IsFactorCritical G)
    (S : Finset V)
    (F : Finset (Sym2 V)) (legal : F ⊆ G.edgeFinset) (onS : ∀ e ∈ F, ∀ v ∈ e, v ∈ S)
    (odd : Odd S.card)
    (nice : ∃ M : (G.induce (Sᶜ : Set V)).Subgraph, M.IsPerfectMatching) :
    ∃ ds, replay G S F ds = true := by
  apply extend_plan G ((crit_iff G).mpr fc) S F legal onS odd
  exact (paired_set G (T := (Sᶜ : Set V)) (by intro x; simp)).mpr nice

/-- **Articulation attachment forces a closed ear.** If every crossing edge of the
old vertex set has the same inside endpoint, then an ear which adds new vertices has
both ends there. It cannot be replaced by an open ear on that same prefix.

Source: Kita, [§2.2, p. 5](https://arxiv.org/pdf/2105.11167v2#page=5), the circuit case of a round ear; this cut consequence is derived here. -/
public theorem closed_at_attachment {S F} {a b z : V} {l : List V} (ok : Admissible G S F (a, l, b))
    (non : l ≠ []) (gate : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → u = z) : a = z ∧ b = z := by
  obtain ⟨ha, hb, _, _, fresh, ch, _⟩ := ok
  change (a :: (l ++ [b])).IsChain G.Adj at ch
  have first {u v : V} (w : List V) (ne : w ≠ []) (m : u ∈ S) (free : ∀ x ∈ w, x ∉ S)
      (path : (u :: (w ++ [v])).IsChain G.Adj) : u = z := by
    cases w with
    | nil => contradiction
    | cons x xs => exact gate u m x (free _ (by simp)) (List.isChain_cons_cons.mp path).1
  refine ⟨first l non ha fresh ch, first (v := a) l.reverse (by simpa using non) hb
    (by simpa using fresh) ?_⟩
  have rev := (walk G a b l ch).reverse.isChain_adj_support; simpa [walk_support] using rev

private lemma unbuilt_paired [Fintype V] [DecidableRel G.Adj] (S F ds)
    (ok : replay G S F ds = true) :
    Paired G (univ \ S) := by
  induction ds generalizing S F with
  | nil =>
    have full : S = univ ∧ F = G.edgeFinset := by simpa [replay] using ok
    rw [full.1, sdiff_self]; exact empty_paired G
  | cons d ds ih =>
    obtain ⟨a, l, b⟩ := d; rw [replay, Bool.and_eq_true, checkEar_iff] at ok
    obtain ⟨good, tail⟩ := ok; have next := ih _ _ tail
    obtain ⟨_, _, nd, ev, free, ch, _⟩ := good
    have canon := pair_list G l nd (show l.IsChain G.Adj from ch.tail.left_of_append) ev
    let U := univ \ (S ∪ l.toFinset)
    have dis : Disjoint l.toFinset U :=
      Finset.disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 (mem_union_right _ m)
    have eq : univ \ S = l.toFinset ∪ U := by
      ext x; simp only [U, mem_sdiff, mem_univ, true_and, mem_union, List.mem_toFinset]
      grind only [free x]
    rw [eq]; exact paired_union G dis canon next

/-- **Every completable prefix is nice.** The complement of its current vertices has
a perfect matching: pair the internal vertices consecutively in each remaining ear.
This is a necessary condition even for a prefix that already contains an odd cycle.

Source: Kita, [§5, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=7), odd ears; the complement matching follows by pairing interiors. -/
public theorem nice_of_replay [Fintype V] [DecidableRel G.Adj] {S F ds}
    (ok : replay G S F ds = true) :
    ∃ M : (G.induce (Sᶜ : Set V)).Subgraph, M.IsPerfectMatching :=
  (paired_set G (s := univ \ S) (by intro x; simp)).mp (unbuilt_paired G _ _ _ ok)

private lemma found {A B : Type*} (f : A → Option B) (l : List A) {b}
    (ok : l.findSome? f = some b) :
    ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp at ok
  | cons a l ih =>
    cases eq : f a with
    | none =>
      obtain ⟨x, m, h⟩ := ih (by simpa [List.findSome?, eq] using ok)
      exact ⟨x, List.mem_cons_of_mem _ m, h⟩
    | some z => have e : z = b := by simpa [List.findSome?, eq] using ok
                exact ⟨a, by simp, e ▸ eq⟩
private lemma hits {A B : Type*} (f : A → Option B) (l : List A) {a b} (m : a ∈ l)
    (ok : f a = some b) :
    ∃ z, l.findSome? f = some z := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    cases eq : f x with
    | some z => exact ⟨z, by simp [List.findSome?, eq]⟩
    | none => rcases List.mem_cons.mp m with rfl | m; · simp [eq] at ok
              simpa [List.findSome?, eq] using ih m

/-- **Bounded odd-ear search.** Try ears from the supplied list, keeping only valid
ones. A failed continuation is backtracked: selecting an arbitrary admissible ear
without checking the remaining graph need not leave a nice prefix. Return an actual
complete certificate, or `none` when the depth or candidate pool is insufficient.

Source: Kita, [§5, Theorem 5.2, p. 7](https://arxiv.org/pdf/2105.11167v2#page=7); bounded exhaustive search is derived here. -/
@[expose] public def search [Fintype V] [DecidableRel G.Adj] (pool : List (Ear V)) :
    ℕ → Finset V → Finset (Sym2 V) → Option (List (Ear V))
  | 0, S, F => if S = univ ∧ F = G.edgeFinset then some [] else none
  | n + 1, S, F => if S = univ ∧ F = G.edgeFinset then some [] else pool.findSome? fun d =>
      if checkEar G S F d then
        (search pool n (S ∪ d.2.1.toFinset) (F ∪ edges (d.1 :: (d.2.1 ++ [d.2.2])))).map (d :: ·)
      else none

/-- **Every returned search result replays.** Soundness requires no completeness
of the supplied pool, and works from an intermediate pair of vertex and edge sets.

Source: Kita, [§5, Definition 5.1, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=7); verifier correctness is derived here. -/
public theorem search_sound [Fintype V] [DecidableRel G.Adj] (pool n S F) {L}
    (ok : search G pool n S F = some L) :
    replay G S F L = true := by
  induction n generalizing S F L with
  | zero => simp only [search] at ok; split at ok <;> simp_all [replay]
  | succ n ih =>
    rw [search] at ok; split at ok
    · simp_all [replay]
    · obtain ⟨d, _, eq⟩ := found _ _ ok; split at eq <;> rename_i good
      · cases h : search G pool n (S ∪ d.2.1.toFinset) (F ∪ edges (d.1 :: (d.2.1 ++ [d.2.2]))) with
        | none => simp [h] at eq
        | some ds => have e : d :: ds = L := by simpa [h] using eq
                     subst L; rw [replay, Bool.and_eq_true]; exact ⟨good, ih _ _ h⟩
      · contradiction
private lemma find_plan [Fintype V] [DecidableRel G.Adj] (pool : List (Ear V)) (n : ℕ) (S F L)
    (mem : ∀ d ∈ L, d ∈ pool) (len : L.length ≤ n) (ok : replay G S F L = true) :
    ∃ ds, search G pool n S F = some ds := by
  induction n generalizing S F L with
  | zero =>
    have eq := List.length_eq_zero_iff.mp (by omega : L.length = 0); subst L
    simpa [search] using (show S = univ ∧ F = G.edgeFinset by simpa [replay] using ok)
  | succ n ih =>
    rw [search]; split_ifs with full; · exact ⟨[], rfl⟩
    cases L with
    | nil => exact (full (by simpa [replay] using ok)).elim
    | cons d l =>
      rw [replay, Bool.and_eq_true] at ok
      obtain ⟨ds, h⟩ := ih _ _ l (fun t m => mem t (List.mem_cons_of_mem _ m))
        (by simpa using len) ok.2
      apply hits _ _ (mem d (by simp)) (b := d :: ds); simp [ok.1, h]

/-- **Enumerate simple interiors up to a length bound.** Prefixing a vertex already
in the word is forbidden. Starting from a list covering every vertex and a bound of
`|V|`, every repetition-free list is included, regardless of its order.

Source: Kita, [§2.2, p. 5](https://arxiv.org/pdf/2105.11167v2#page=5), ear interiors; finite enumeration is derived here. -/
@[expose] public def interiors (order : List V) : ℕ → List (List V)
  | 0 => [[]]
  | n + 1 => [] :: order.flatMap fun v =>
      ((interiors order n).filter fun l => decide (v ∉ l)).map (v :: ·)
private lemma has_word (order : List V) (all : ∀ v, v ∈ order) (n : ℕ) (l : List V)
    (len : l.length ≤ n) (nd : l.Nodup) : l ∈ interiors order n := by
  induction n generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp (by omega : l.length = 0), interiors]
  | succ n ih =>
    cases l with
    | nil => simp [interiors]
    | cons x l =>
      apply List.mem_cons_of_mem; apply List.mem_flatMap.mpr
      refine ⟨x, all x, List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
      exact List.mem_filter.mpr ⟨ih l (by simpa using len) nd.of_cons, decide_eq_true nd.notMem⟩

/-- **Return an odd-ear decomposition or reject the graph.** Candidate endpoints and
interiors are taken from the supplied vertex order, and the search depth is the edge
count. This exhaustive reference algorithm does not claim the complexity of specialized
matching algorithms. Completeness requires the order to contain every vertex.

Source: Kita, [§5, Theorem 5.2, p. 7](https://arxiv.org/pdf/2105.11167v2#page=7); the finite recognition algorithm is derived here. -/
@[expose] public def build [Fintype V] [DecidableRel G.Adj] (r : V) (order : List V) :=
  let inner := (interiors order (Fintype.card V)).filter fun l => decide (Even l.length)
  let pool := order.flatMap fun a => order.flatMap fun b => inner.map fun l => (a, l, b)
  search G pool G.edgeFinset.card {r} ∅

/-- **Exact recognition with a certificate.** The bounded search succeeds exactly
for factor-critical graphs. A returned sequence exhausts the actual graph from the
chosen root, including all edges absent from the initial nontrivial ears.

Source: Lovász, *A note on factor-critical graphs* (1972) (not read; unverified); Kita, [§5, Theorem 5.2, p. 7](https://arxiv.org/pdf/2105.11167v2#page=7); the executable recognition criterion follows from the proof. -/
public theorem build_iff [Fintype V] [DecidableRel G.Adj] (r : V) (order : List V)
    (all : ∀ x, x ∈ order) :
    (∃ ds, build G r order = some ds) ↔ IsFactorCritical G := by
  constructor
  · rintro ⟨ds, ok⟩; apply (lovasz_iff G r).mpr; exact ⟨ds, search_sound G _ _ _ _ ok⟩
  · intro fc; obtain ⟨ds, h⟩ := (lovasz_iff G r).mp fc
    have good {S F} (L) (valid : replay G S F L = true) :
      ∀ d ∈ L, d.2.1.Nodup ∧ Even d.2.1.length := by
      induction L generalizing S F with
      | nil => simp
      | cons p ps ih =>
        rw [replay, Bool.and_eq_true, checkEar_iff] at valid
        intro d m; rcases List.mem_cons.mp m with rfl | m; · exact ⟨valid.1.2.2.1, valid.1.2.2.2.1⟩
        exact ih valid.2 d m
    have cnt := count_ears G r h; have pos := Fintype.card_pos_iff.mpr (⟨r⟩ : Nonempty V)
    apply find_plan G _ _ _ _ ds _ (by omega) h
    intro d m; obtain ⟨nd, even⟩ := good ds h d m
    exact List.mem_flatMap.mpr ⟨d.1, all _, List.mem_flatMap.mpr ⟨d.2.2, all _, List.mem_map.mpr
      ⟨d.2.1, List.mem_filter.mpr ⟨has_word order all _ _ nd.length_le_card nd,
        decide_eq_true even⟩, rfl⟩⟩⟩


/-- **Nice-prefix completion criterion.** In a factor-critical graph, for a legal
partial edge set on an odd vertex set, a suffix building the whole graph exists if
and only if the complementary induced graph has a perfect matching. A merely admissible
next ear need not preserve this property.

Source: Kita, [§5, Theorem 5.2 and Proposition 5.4, p. 7](https://arxiv.org/pdf/2105.11167v2#page=7); this prefix criterion combines the alternating construction with pairing the remaining interiors. -/
public theorem completion_iff [Fintype V] [DecidableRel G.Adj] (fc : IsFactorCritical G)
    (S : Finset V) (F : Finset (Sym2 V)) (legal : F ⊆ G.edgeFinset)
    (onS : ∀ e ∈ F, ∀ v ∈ e, v ∈ S) (odd : Odd S.card) :
    (∃ ds, replay G S F ds = true) ↔ ∃ M : (G.induce (Sᶜ : Set V)).Subgraph, M.IsPerfectMatching :=
  ⟨fun ⟨_, ok⟩ => nice_of_replay G ok, complete_prefix G fc S F legal onS odd⟩

/-- **Every generated certificate replays from its designated root.** Even a list
omitting some vertices cannot lead to a false positive. Coverage of the vertex order
is needed only for the converse in `build_iff`.

Source: Kita, [§5, Definition 5.1, pp. 6–7](https://arxiv.org/pdf/2105.11167v2#page=7); soundness of the generator is derived here. -/
public theorem build_sound [Fintype V] [DecidableRel G.Adj] (r : V) (order : List V) {L}
    (ok : build G r order = some L) : replay G {r} ∅ L = true := search_sound G _ _ _ _ ok

end SimpleGraph.OddEars
