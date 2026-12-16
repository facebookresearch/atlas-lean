/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Max

/-!
# Kotzig's matched bridge

Use paths of disjoint odd blocks. A block can be internally matched after exposing any one
of its vertices. Closing an odd prefix therefore contracts it without losing that property.
-/
namespace SimpleGraph.Kotzig
open Finset Function
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private abbrev Fits (S : Finset V) (f : V → V) := ∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ G.Adj x (f x)

private abbrev Fill (S : Finset V) := ∃ f, Fits G S f

private abbrev Flex (S : Finset V) := S.Nonempty ∧ ∀ x ∈ S, Fill G (S.erase x)

private abbrev Link (A B : Finset V) := ∃ x ∈ A, ∃ y ∈ B, G.Adj x y
omit [DecidableEq V] in
private lemma empty_fill : Fill G ∅ := ⟨id, fun _ h => (notMem_empty _ h).elim⟩

private lemma singleton_flex (x : V) : Flex G {x} :=
  ⟨singleton_nonempty _, by simpa using empty_fill G⟩

private lemma fits_union {A B : Finset V} {f g : V → V} (ha : Fits G A f) (hb : Fits G B g)
    (dj : Disjoint A B) : Fits G (A ∪ B) (fun v => if v ∈ A then f v else g v) := by
  intro x hx; by_cases a : x ∈ A
  · obtain ⟨m, i, e⟩ := ha x a; simp [a, m, i, e]
  · obtain ⟨m, i, e⟩ := hb x ((mem_union.mp hx).resolve_left a)
    have n := Finset.disjoint_right.mp dj m; simp [a, n, m, i, e]

private lemma fill_union {A B : Finset V} (a : Fill G A) (b : Fill G B) (dis : Disjoint A B) :
    Fill G (A ∪ B) := by
  obtain ⟨f, h⟩ := a; obtain ⟨g, k⟩ := b; exact ⟨_, fits_union G h k dis⟩

private lemma expose_pair {A B : Finset V} (dis : Disjoint A B) (a : Flex G A) (b : Flex G B)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (adj : G.Adj x y) :
    ∃ f, Fits G (A ∪ B) f ∧ f x = y ∧ ∀ u ∈ A, u ≠ x → f u ∈ A := by
  obtain ⟨g, hg⟩ := a.2 x hx; obtain ⟨h, hh⟩ := b.2 y hy
  let f (v) := if v = x then y else if v = y then x else if v ∈ A then g v else h v
  have xy := adj.ne; have yA := Finset.disjoint_right.mp dis hy
  have left {v} (m : v ∈ A) (ne : v ≠ x) : f v = g v := by
    simp [f, ne, m, show v ≠ y from fun eq => yA (eq ▸ m)]
  have right {v} (m : v ∈ B) (ne : v ≠ y) : f v = h v := by
    simp [f, ne, Finset.disjoint_right.mp dis m,
      show v ≠ x from fun eq => (Finset.disjoint_left.mp dis hx) (show x ∈ B from eq ▸ m)]
  refine ⟨f, ?_, by simp [f], ?_⟩
  · intro v hv; by_cases vx : v = x
    · subst v; simp [f, hy, xy.symm, adj]
    by_cases vy : v = y
    · subst v; simp [f, hx, xy.symm, adj.symm]
    rcases mem_union.mp hv with m | m
    · obtain ⟨inA, eq, e⟩ := hg v (mem_erase.mpr ⟨vx, m⟩)
      rw [left m vx, left (mem_erase.mp inA).2 (mem_erase.mp inA).1]
      exact ⟨mem_union_left _ (mem_erase.mp inA).2, eq, e⟩
    · obtain ⟨inB, eq, e⟩ := hh v (mem_erase.mpr ⟨vy, m⟩)
      rw [right m vy, right (mem_erase.mp inB).2 (mem_erase.mp inB).1]
      exact ⟨mem_union_right _ (mem_erase.mp inB).2, eq, e⟩
  · intro u hu ne; rw [left hu ne]; exact (mem_erase.mp (hg _ (mem_erase.mpr ⟨ne, hu⟩)).1).2

private lemma paired {A B : Finset V} (dis : Disjoint A B) (a : Flex G A) (b : Flex G B)
    (edge : Link G A B) : Fill G (A ∪ B) := by
  obtain ⟨x, hx, y, hy, e⟩ := edge; obtain ⟨f, h, _⟩ := expose_pair G dis a b hx hy e; exact ⟨f, h⟩

private def matching {f : V → V} (h : ∀ x, f (f x) = x ∧ G.Adj x (f x)) : G.Subgraph where
  verts := Set.univ
  Adj x y := f x = y
  adj_sub := by rintro x _ rfl; exact (h x).2
  edge_vert _ := Set.mem_univ _
  symm := by constructor; rintro x _ rfl; exact (h x).1
omit [DecidableEq V] in
private lemma perfect {f : V → V} (h : ∀ x, f (f x) = x ∧ G.Adj x (f x)) :
    (matching G h).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun x => ⟨f x, rfl, fun w eq => (show f x = w from eq).symm⟩

private noncomputable def mate {M : G.Subgraph} (p : M.IsPerfectMatching) (x : V) :=
  (Subgraph.isPerfectMatching_iff.mp p x).choose
omit [DecidableEq V] in
private lemma matched {M : G.Subgraph} (p : M.IsPerfectMatching) (x : V) : M.Adj x (mate G p x) :=
  (Subgraph.isPerfectMatching_iff.mp p x).choose_spec.1
omit [DecidableEq V] in
private lemma mate_mate {M : G.Subgraph} (p : M.IsPerfectMatching) (x : V) :
    mate G p (mate G p x) = x :=
  p.1.eq_of_adj_left (matched G p _) (M.adj_symm (matched G p x))
variable [Fintype V]

private abbrev UniqueM (M : G.Subgraph) := ∀ N : G.Subgraph, N.IsPerfectMatching → N = M

private lemma forced {M : G.Subgraph} (p : M.IsPerfectMatching) (unique : UniqueM G M)
    {A B R : Finset V}
    (dis : Disjoint A B) (out : Disjoint (A ∪ B) R) (all : A ∪ B ∪ R = univ)
    (a : Flex G A) (b : Flex G B) (rest : Fill G R)
    {x y} (hx : x ∈ A) (hy : y ∈ B) (adj : G.Adj x y) :
    M.Adj x y ∧ ∀ u ∈ A, u ≠ x → mate G p u ∈ A := by
  obtain ⟨f, h, xy, bound⟩ := expose_pair G dis a b hx hy adj; obtain ⟨g, r⟩ := rest
  let t (v) := if v ∈ A ∪ B then f v else g v
  have total := fits_union G h r out; rw [all] at total
  have h (v) : t (t v) = v ∧ G.Adj v (t v) := (total v (mem_univ _)).2
  have eq := unique _ (perfect G h)
  have same (v) : mate G p v = t v :=
    p.1.eq_of_adj_left (matched G p v) (eq ▸ (show (matching G h).Adj v (t v) from rfl))
  refine ⟨?_, ?_⟩
  · have atx := matched G p x; rw [same] at atx; simpa [t, hx, xy] using atx
  · intro u hu ne; rw [same]; simpa [t, hu] using bound _ hu ne

private def covered : List (Finset V) → Finset V
  | [] => ∅
  | a :: l => a ∪ covered l
omit [Fintype V] in
private lemma in_cover {l : List (Finset V)} {x} : x ∈ covered l ↔ ∃ A ∈ l, x ∈ A := by
  induction l <;> simp [covered, *]
omit [Fintype V] in
private lemma cover_append (l r : List (Finset V)) : covered (l ++ r) = covered l ∪ covered r := by
  induction l <;> simp [covered, *, union_assoc]
omit [Fintype V] in
private lemma cover_perm {l r : List (Finset V)} (p : l.Perm r) : covered l = covered r := by
  ext; simp only [in_cover, p.mem_iff]

private abbrev Blocks (l : List (Finset V)) := l.Pairwise Disjoint ∧ ∀ A ∈ l, Flex G A
omit [Fintype V] in
private lemma dis_cover {a : Finset V} {l : List (Finset V)} :
    Disjoint a (covered l) ↔ ∀ b ∈ l, Disjoint a b := by
  constructor
  · intro h b hb; exact h.mono_right fun x hx => in_cover.mpr ⟨b, hb, hx⟩
  · intro h; apply Finset.disjoint_left.mpr; intro x hx m
    obtain ⟨b, hb, xb⟩ := in_cover.mp m; exact Finset.disjoint_left.mp (h b hb) hx xb
omit [Fintype V] in
private lemma blocks_cons {a : Finset V} {l} : Blocks G (a :: l) ↔
    Disjoint a (covered l) ∧ Flex G a ∧ Blocks G l := by
  rw [dis_cover]; simp only [Blocks, List.pairwise_cons, List.forall_mem_cons]; tauto
omit [Fintype V] in
private lemma blocks_append {l r : List (Finset V)} : Blocks G (l ++ r) ↔
    Disjoint (covered l) (covered r) ∧ Blocks G l ∧ Blocks G r := by
  have eq : Disjoint (covered l) (covered r) ↔ ∀ a ∈ l, ∀ b ∈ r, Disjoint a b := by
    rw [disjoint_comm, dis_cover]; apply forall₂_congr; intro a _; rw [disjoint_comm, dis_cover]
  rw [eq]; simp only [Blocks, List.pairwise_append, List.forall_mem_append]; tauto
omit [Fintype V] in
private lemma fold_pairs : ∀ {l : List (Finset V)}, Blocks G l → l.IsChain (Link G) →
    l.length % 2 = 0 → Fill G (covered l)
  | [], _, _, _ => empty_fill G
  | [a], _, _, h => by simp at h
  | a :: b :: r, h, c, even => by
      obtain ⟨d, fa, hb⟩ := (blocks_cons G).mp h
      obtain ⟨d', fb, rest⟩ := (blocks_cons G).mp hb
      change Disjoint a (b ∪ covered r) at d
      obtain ⟨ab, ar⟩ := Finset.disjoint_union_right.mp d
      have together := paired G ab fa fb c.rel
      change Fill G (a ∪ (b ∪ covered r)); rw [← union_assoc]
      exact fill_union G together (fold_pairs rest c.tail.tail (by simp at even; omega))
        (Finset.disjoint_union_left.mpr ⟨ar, d'⟩)

omit [DecidableEq V] [Fintype V] in
private lemma link_symm {a b : Finset V} (h : Link G a b) : Link G b a := by
  obtain ⟨x, hx, y, hy, adj⟩ := h; exact ⟨y, hy, x, hx, adj.symm⟩
omit [Fintype V] in
private lemma blocks_perm {l r : List (Finset V)} (p : l.Perm r) (h : Blocks G l) : Blocks G r :=
  ⟨(List.Perm.pairwise_iff (R := fun a b : Finset V => Disjoint a b)
    (fun {_ _} d => Disjoint.symm d) p).mp h.1,
    fun _ k => h.2 _ (p.mem_iff.mpr k)⟩
omit [DecidableEq V] [Fintype V] in
private lemma rotate_drop {a : Finset V} (l r : List (Finset V))
    (h : (l ++ a :: r).IsChain (Link G))
    (wrap : ∀ x ∈ (l ++ a :: r).getLast?, ∀ y ∈ (l ++ a :: r).head?, Link G x y) :
    (r ++ l).IsChain (Link G) := by
  apply h.right_of_append.tail.append h.left_of_append; intro x hx y hy
  apply wrap
  · have eq : r.getLast? = some x := hx
    cases r <;> simp_all [List.getLast?_append, List.getLast?_cons]
  · have eq : l.head? = some y := hy; cases l <;> simp_all
omit [Fintype V] in
-- Rotate around the block containing the exposed vertex. The remaining blocks form an
-- even path, so pairing neighbors covers everything except that one exposed vertex.
private lemma cycle_flex (l : List (Finset V)) (bl : Blocks G l) (chain : l.IsChain (Link G))
    (odd : l.length % 2 = 1)
    (wrap : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, Link G x y) : Flex G (covered l) := by
  constructor
  · cases l with
    | nil => simp at odd
    | cons a t => obtain ⟨x, hx⟩ := (bl.2 a List.mem_cons_self).1; exact ⟨x, mem_union_left _ hx⟩
  · intro x hx; obtain ⟨a, mem, xa⟩ := in_cover.mp hx
    obtain ⟨p, r, eq⟩ := List.append_of_mem mem; subst l
    have pm : (p ++ a :: r).Perm (a :: (r ++ p)) := by
      simpa [List.append_assoc] using (List.perm_append_comm (l₁ := p) (l₂ := a :: r))
    obtain ⟨dj, fa, rest⟩ := (blocks_cons G).mp (blocks_perm G pm bl)
    have even : (r ++ p).length % 2 = 0 := by simp at odd ⊢; omega
    have filled := fill_union G (fa.2 x xa)
      (fold_pairs G rest (rotate_drop G p r chain wrap) even) (dj.mono_left (erase_subset ..))
    rw [cover_perm pm]; change Fill G ((a ∪ covered (r ++ p)).erase x)
    have no := Finset.disjoint_left.mp dj xa
    have eq : (a ∪ covered (r ++ p)).erase x = a.erase x ∪ covered (r ++ p) := by
      ext y; simp only [mem_erase, mem_union]; grind
    exact eq ▸ filled

private structure Road (l : List (Finset V)) : Prop where
  blocks : Blocks G l
  chain : l.IsChain (Link G)
  even : l.length % 2 = 0
  rest : Fill G (univ \ covered l)
omit [Fintype V] in
private lemma remove_pair {S : Finset V} {f : V → V} (fit : Fits G S f) {x} (hx : x ∈ S) :
    Fill G ((S.erase x).erase (f x)) := by
  refine ⟨f, ?_⟩; intro v hv; obtain ⟨vy, hv⟩ := mem_erase.mp hv; obtain ⟨vx, m⟩ := mem_erase.mp hv
  obtain ⟨inside, inv, adj⟩ := fit v m
  exact ⟨mem_erase.mpr ⟨fun eq => vx (inv ▸ (fit x hx).2.1 ▸ congrArg f eq),
    mem_erase.mpr ⟨fun eq => vy (inv ▸ congrArg f eq), inside⟩⟩, inv, adj⟩

private lemma grow {l : List (Finset V)} (road : Road G l) {y : V} (outside : y ∉ covered l)
    (touch : ∀ a ∈ l.head?, Link G {y} a) :
    ∃ r, Road G r ∧ (covered l).card < (covered r).card := by
  obtain ⟨f, h⟩ := road.rest; have hy : y ∈ univ \ covered l := mem_sdiff.mpr ⟨mem_univ _, outside⟩
  have fy := h y hy; let z := f y
  have zs : z ∉ covered l := (mem_sdiff.mp fy.1).2; have ne : z ≠ y := fy.2.2.ne.symm
  let r := {z} :: {y} :: l; refine ⟨r, ?_, ?_⟩
  · refine ⟨(blocks_cons G).mpr ⟨?_, singleton_flex G z,
      (blocks_cons G).mpr ⟨by simpa using outside, singleton_flex G y, road.blocks⟩⟩, ?_, ?_, ?_⟩
    · simp [covered, ne, zs]
    · apply List.isChain_cons_cons.mpr
      exact ⟨⟨z, by simp, y, by simp, fy.2.2.symm⟩,
        List.isChain_cons.mpr ⟨touch, road.chain⟩⟩
    · have e := road.even; simp [r]; omega
    · have eq : univ \ covered r = ((univ \ covered l).erase y).erase z := by
        ext v; simp [r, covered, ne_comm, and_left_comm]
      exact eq ▸ remove_pair G h hy
  · change (covered l).card < ({z} ∪ ({y} ∪ covered l)).card
    apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun _ m => mem_union_right _ (mem_union_right _ m), ?_⟩
    intro eq; exact outside (eq ▸ mem_union_right _ (mem_union_left _ (mem_singleton_self y)))
-- Maximize the number of vertices covered, then minimize the number of blocks.
private lemma optimal {M : G.Subgraph} (p : M.IsPerfectMatching) : ∃ l, Road G l ∧
    (∀ r, Road G r → (covered r).card ≤ (covered l).card) ∧
    ∀ r, Road G r → (covered r).card = (covered l).card → l.length ≤ r.length := by
  classical
  let P (k : ℕ) := ∃ l, Road G l ∧ (covered l).card = k
  have empty : Road G [] := ⟨by simp [Blocks], by simp, by simp, by
    simpa [covered] using (show Fill G univ from
      ⟨mate G p, fun x _ => ⟨mem_univ _, mate_mate .., M.adj_sub (matched G p x)⟩⟩)⟩
  let m := Nat.findGreatest P (Fintype.card V)
  have pm : P m := Nat.findGreatest_spec (m := 0) (by omega) ⟨[], empty, rfl⟩
  let Q (n : ℕ) := ∃ l, Road G l ∧ (covered l).card = m ∧ l.length = n
  have ex : ∃ n, Q n := by obtain ⟨l, h, sz⟩ := pm; exact ⟨l.length, l, h, sz, rfl⟩
  obtain ⟨l, h, sz, len⟩ := Nat.find_spec ex
  refine ⟨l, h, fun r hr => sz ▸ Nat.le_findGreatest (covered r).card_le_univ ⟨r, hr, rfl⟩, ?_⟩
  intro r hr eq; rw [len]; exact Nat.find_min' ex ⟨r, hr, eq.trans sz, rfl⟩

private lemma boundary {M : G.Subgraph} (p : M.IsPerfectMatching) (unique : UniqueM G M)
    {A C : Finset V} {mid tail : List (Finset V)}
    (road : Road G (A :: (mid ++ C :: tail))) (even : mid.length % 2 = 0)
    {x y} (xa : x ∈ A) (yc : y ∈ C) (adj : G.Adj x y) :
    M.Adj x y ∧ ∀ u ∈ A, u ≠ x → mate G p u ∈ A := by
  let R := mid ++ tail; let l := A :: (mid ++ C :: tail); let O := univ \ covered l
  have pm : l.Perm (A :: C :: R) := (List.perm_middle (a := C) (l₁ := mid) (l₂ := tail)).cons A
  have b := blocks_perm G pm road.blocks; obtain ⟨dA, fa, b⟩ := (blocks_cons G).mp b
  obtain ⟨dC, fc, b⟩ := (blocks_cons G).mp b; change Disjoint A (C ∪ covered R) at dA
  obtain ⟨ac, ar⟩ := Finset.disjoint_union_right.mp dA
  obtain ⟨sep, bm, bt⟩ := (blocks_append G).mp b
  have ch := road.chain.tail; change (mid ++ C :: tail).IsChain (Link G) at ch
  have et : tail.length % 2 = 0 := by have h := road.even; simp at h; omega
  have fill : Fill G (covered R) := by
    rw [show covered R = covered mid ∪ covered tail from cover_append ..]
    exact fill_union G (fold_pairs G bm ch.left_of_append even)
      (fold_pairs G bt ch.right_of_append.tail et) sep
  have total : covered l = (A ∪ C) ∪ covered R := by rw [cover_perm pm]; simp [covered, union_assoc]
  have ext : Disjoint ((A ∪ C) ∪ covered R) O := by rw [← total]; exact disjoint_sdiff_self_right
  have eo := Finset.disjoint_union_left.mp ext
  apply forced G p unique ac
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_left.mpr ⟨ar, dC⟩, eo.1⟩) _ fa fc
    (fill_union G fill road.rest eo.2) xa yc adj
  rw [←union_assoc, ← total]; exact union_sdiff_of_subset (subset_univ _)

private lemma shorten {A C : Finset V} {mid tail : List (Finset V)}
    (road : Road G (A :: (mid ++ C :: tail)))
    (odd : mid.length % 2 = 1) (touch : Link G A C) :
    ∃ r, Road G r ∧ covered r = covered (A :: (mid ++ C :: tail)) ∧
      r.length < (A :: (mid ++ C :: tail)).length := by
  let pre := A :: (mid ++ [C]); let l := A :: (mid ++ C :: tail)
  have decomp : pre ++ tail = l := by simp [pre, l]
  have bl := (blocks_append G).mp (decomp ▸ road.blocks : Blocks G (pre ++ tail))
  have ch : (pre ++ tail).IsChain (Link G) := decomp ▸ road.chain
  have k := cycle_flex G pre bl.2.1 ch.left_of_append (by simp [pre]; omega) (by
    have endEq : pre = (A :: mid) ++ [C] := rfl
    have last : pre.getLast? = some C := by rw [endEq, List.getLast?_append]; rfl
    intro x hx y hy; change pre.getLast? = some x at hx; rw [last] at hx
    obtain rfl := Option.some.inj hx; have hy' : A = y := Option.some.inj hy
    subst y; exact link_symm G touch)
  have sub : C ⊆ covered pre := fun x hx => in_cover.mpr ⟨C, by simp [pre], hx⟩
  have con : (covered pre :: tail).IsChain (Link G) := by
    apply List.isChain_cons.mpr; refine ⟨?_, ch.right_of_append⟩; intro B hB
    have ne := (List.isChain_cons_split.mp road.chain).2.rel_head? hB
    obtain ⟨x, hx, y, hy, e⟩ := ne; exact ⟨x, sub hx, y, hy, e⟩
  have same : covered (covered pre :: tail) = covered l :=
    (cover_append pre tail).symm.trans (congrArg covered decomp)
  refine ⟨covered pre :: tail, ⟨(blocks_cons G).mpr ⟨bl.1, k, bl.2.2⟩, con, ?_,
    same ▸ road.rest⟩, same, ?_⟩
  · have e := road.even; simp at e ⊢; omega
  · simp
omit [DecidableEq V] [Fintype V] in
private lemma bridge_of_boundary {A : Finset V} {x y} (hx : x ∈ A) (hy : y ∉ A)
    (only : ∀ u ∈ A, ∀ v ∉ A, G.Adj u v → u = x ∧ v = y) :
    G.IsBridge s(x, y) := by
  change ¬ (G.deleteEdges {s(x, y)}).Reachable x y; rintro ⟨p⟩
  have keep {v w} (q : (G.deleteEdges {s(x, y)}).Walk v w) : v ∈ A → w ∈ A := by
    induction q with
    | nil => exact id
    | cons e _ ih =>
      intro vA; apply ih; by_contra out; obtain ⟨rfl, rfl⟩ := only _ vA _ out e.1
      exact (deleteEdges_adj.mp e).2 (Set.mem_singleton _)
  exact hy (keep p hx)

omit [DecidableEq V] [Fintype V] in
/-- **Kotzig's matched-bridge theorem.** A unique perfect matching of a nonempty finite
simple graph contains a bridge of the ambient graph. In particular this holds for every
nonempty connected graph, whether or not it is bipartite. The matching is an actual spanning
Mathlib matching, and the bridge is tested after deleting its edge alone.

Source: Gleb Nenashev, [*A short proof of Kotzig's theorem*, Theorem 1, p. 1](https://arxiv.org/pdf/1402.0949v1#page=1), for connected graphs, crediting Anton Kotzig (1959; original not read; unverified).
The block-path proof here also covers disconnected nonempty graphs. -/
public theorem matched_bridge [Finite V] [Nonempty V] {M : G.Subgraph} (p : M.IsPerfectMatching)
    (unique : ∀ N : G.Subgraph, N.IsPerfectMatching → N = M) :
    ∃ x y, M.Adj x y ∧ G.IsBridge s(x, y) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨l, road, maxi, mini⟩ := optimal G p
  cases l with
  | nil =>
    let y : V := Classical.arbitrary _
    obtain ⟨r, hr, lt⟩ := grow G road (y := y) (by simp [covered]) (by simp)
    exact ((Nat.not_lt_of_ge (maxi r hr)) lt).elim
  | cons A tail =>
    cases tail with
    | nil => have e := road.even; simp at e
    | cons B rest =>
      obtain ⟨x, xa, y, yb, adj⟩ := road.chain.rel
      have f := boundary G p unique (mid := []) road rfl xa yb adj
      have dis : Disjoint A B := (List.pairwise_cons.mp road.blocks.1).1 _ List.mem_cons_self
      have yout := Finset.disjoint_right.mp dis yb
      refine ⟨x, y, f.1, bridge_of_boundary G xa yout ?_⟩
      intro u ua v outside uv
      -- An edge leaving the road lets us prepend the external vertex and its mate.
      have inside : v ∈ covered (A :: B :: rest) := by
        by_contra away
        obtain ⟨r, hr, lt⟩ := grow G road away (by
          simpa using (show Link G {v} A from ⟨v, mem_singleton_self _, u, ua, uv.symm⟩))
        exact (Nat.not_lt_of_ge (maxi r hr)) lt
      obtain ⟨C, cm, vc⟩ := in_cover.mp inside; rcases List.mem_cons.mp cm with rfl | cm
      · exact (outside vc).elim
      obtain ⟨mid, end', decomp⟩ := List.append_of_mem cm
      have r' : Road G (A :: (mid ++ C :: end')) := decomp ▸ road
      -- An even middle can be paired internally, forcing uv in the unique matching.
      -- An odd middle closes a contractible odd prefix, contradicting the tie-break.
      by_cases ev : mid.length % 2 = 0
      · have force := (boundary G p unique r' ev ua vc uv).1
        have ux : u = x := by
          by_contra ne; apply outside; rw [← p.1.eq_of_adj_left (matched G p u) force]
          exact f.2 u ua ne
        subst u; exact ⟨rfl, p.1.eq_of_adj_left force f.1⟩
      · obtain ⟨r, hr, same, lt⟩ := shorten G r' (by omega) ⟨u, ua, v, vc, uv⟩
        rw [← decomp] at same lt
        exact ((Nat.not_lt_of_ge (mini r hr (congrArg Finset.card same))) lt).elim

open scoped symmDiff in
omit [DecidableEq V] [Fintype V] in
/-- **Perfect matchings agree on every bridge.** If a bridge belongs to one perfect matching,
it belongs to every perfect matching. A difference there would put the bridge on a cycle of
the symmetric difference. Being a bridge alone does not say that any matching uses it.

Source: Lê Thành Dũng Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for the matched-bridge decomposition; agreement follows from alternating cycles. -/
public theorem bridge_forced [Finite V] {M N : G.Subgraph} (m : M.IsPerfectMatching)
    (n : N.IsPerfectMatching) {x y} (bridge : G.IsBridge s(x, y)) (xy : M.Adj x y) : N.Adj x y := by
  by_contra no; let D := M.spanningCoe ∆ N.spanningCoe
  have le : D ≤ G := by
    intro v w h; rcases h with h | h
    · exact M.adj_sub h.1
    · exact N.adj_sub h.1
  have adj : D.Adj x y := Or.inl ⟨xy, no⟩
  exact (isBridge_iff.mp bridge)
    ((m.symmDiff_isCycles n).reachable_deleteEdges adj |>.mono (deleteEdges_mono le))

private abbrev Valid (S : Finset V) (f : V → V) := Fits G S f ∧ ∀ x ∉ S, f x = x

private abbrev Sol (S : Finset V) := {f : V → V // Valid G S f}

private abbrev part (S : Finset V) := G.induce (S : Set V)

private noncomputable def pmEquiv (S : Finset V) :
    Sol G S ≃ {M : (part G S).Subgraph // M.IsPerfectMatching} := by
  classical
  let g (s : Sol G S) (v : S) : S := ⟨s.val v.val, (s.prop.1 _ v.prop).1⟩
  have prop (s : Sol G S) (v : S) : g s (g s v) = v ∧ (part G S).Adj v (g s v) :=
    ⟨Subtype.ext (s.prop.1 _ v.prop).2.1, (s.prop.1 _ v.prop).2.2⟩
  let f (M : {M : (part G S).Subgraph // M.IsPerfectMatching}) (v : V) :=
    if h : v ∈ S then (mate (part G S) M.prop ⟨v, h⟩).val else v
  have atV (M) {v : V} (h : v ∈ S) : f M v = (mate (part G S) M.prop ⟨v, h⟩).val := dite_eq_left h
  have good (M) : Valid G S (f M) := by
    constructor
    · intro v h; rw [atV M h, atV M (mate _ M.prop ⟨v, h⟩).prop]
      exact ⟨(mate _ M.prop ⟨v, h⟩).prop, congrArg Subtype.val (mate_mate _ M.prop _),
        M.val.adj_sub (matched _ M.prop ⟨v, h⟩)⟩
    · intro v no; simp [f, no]
  refine ⟨fun s => ⟨_, perfect _ (prop s)⟩, fun M => ⟨f M, good M⟩, ?_, ?_⟩
  · intro s; apply Subtype.ext; funext v; change f ⟨_, perfect _ (prop s)⟩ v = s.val v
    by_cases h : v ∈ S
    · rw [atV _ h]
      exact congrArg Subtype.val (show mate _ (perfect _ (prop s)) ⟨v, h⟩ = g s ⟨v, h⟩ from
        ((perfect _ (prop s)).1.eq_of_adj_left (matched ..) rfl))
    · simp [f, h, s.prop.2 v h]
  · intro M; apply Subtype.ext; apply Subgraph.ext
    · exact Set.eq_univ_of_forall M.prop.2 |>.symm
    · funext x y; apply propext; change g _ x = y ↔ M.val.Adj x y
      have eq : g (⟨f M, good M⟩ : Sol G S) x = mate _ M.prop x := Subtype.ext (atV M x.prop)
      rw [eq]; exact ⟨fun k => k ▸ matched _ M.prop x,
        fun adj => M.prop.1.eq_of_adj_left (matched ..) adj⟩
omit [Fintype V] in
private lemma pm_adj (S : Finset V) (f : Sol G S) (x y : S) :
    ((pmEquiv G S f).val).Adj x y ↔ f.val x.val = y.val := by
  change ((⟨f.val x.val, (f.prop.1 _ x.prop).1⟩ : S) = y) ↔ _; exact Subtype.ext_iff

private abbrev rigid (S : Finset V) := ∃! f, Valid G S f

private lemma unique_forward {A B : Type*} {p : A → Prop} {q : B → Prop} (f : Subtype p ≃ Subtype q)
    (ex : ∃! a, p a) : ∃! b, q b := by
  obtain ⟨a, ha, uniq⟩ := ex
  refine ⟨(f ⟨a, ha⟩).val, (f ⟨a, ha⟩).prop, fun b hb => ?_⟩
  apply congrArg Subtype.val (a₁ := (⟨b, hb⟩ : Subtype q)) (a₂ := f ⟨a, ha⟩)
  apply f.symm.injective; rw [f.symm_apply_apply]
  exact Subtype.ext (uniq _ (f.symm ⟨b, hb⟩).prop)

private lemma equiv_unique {α β : Type*} {P : α → Prop} {Q : β → Prop} (e : Subtype P ≃ Subtype Q) :
    (∃! a, P a) ↔ ∃! b, Q b := by
  exact ⟨unique_forward e, unique_forward e.symm⟩
omit [DecidableEq V] [Fintype V] in
private lemma rigid_iff (S : Finset V) :
    rigid G S ↔ ∃! M : (part G S).Subgraph, M.IsPerfectMatching := by
  classical exact equiv_unique (pmEquiv G S)

private abbrev rest (S : Finset V) (x y : V) := (S.erase x).erase y

private def install (x y : V) (f : V → V) (v : V) := if v = x then y else if v = y then x else f v

private def clear (x y : V) (f : V → V) (v : V) := if v = x ∨ v = y then v else f v
omit [Fintype V] in
private lemma install_ok {S : Finset V} {x y} (hx : x ∈ S) (hy : y ∈ S) (adj : G.Adj x y)
    {f} (h : Valid G (rest S x y) f) : Valid G S (install x y f) := by
  have xy := adj.ne; constructor
  · intro v mem; by_cases vx : v = x <;> by_cases vy : v = y
    · exact (xy (vx.symm.trans vy)).elim
    · subst v; simp [install, xy.symm, hy, adj]
    · subst v; simp [install, xy.symm, hx, adj.symm]
    · have ⟨fm, inv, e⟩ := h.1 _ (mem_erase.mpr ⟨vy, mem_erase.mpr ⟨vx, mem⟩⟩)
      obtain ⟨fy, m⟩ := mem_erase.mp fm
      obtain ⟨fx, m⟩ := mem_erase.mp m
      simp [install, vx, vy, fx, fy, m, inv, e]
  · intro v no; have vx : v ≠ x := fun k => no (k ▸ hx)
    have vy : v ≠ y := fun k => no (k ▸ hy)
    simp [install, vx, vy, h.2 v (by simp [rest, no])]
omit [Fintype V] in
private lemma clear_ok {S : Finset V} {x y} (hx : x ∈ S) {f} (h : Valid G S f) (xy : f x = y) :
    Valid G (rest S x y) (clear x y f) := by
  have yx : f y = x := xy ▸ (h.1 x hx).2.1
  constructor
  · intro v hv; obtain ⟨vy, hv⟩ := mem_erase.mp hv; obtain ⟨vx, m⟩ := mem_erase.mp hv
    obtain ⟨fm, inv, e⟩ := h.1 _ m
    have fx : f v ≠ x := fun k => vy (inv ▸ xy ▸ congrArg f k)
    have fy : f v ≠ y := fun k => vx (inv ▸ yx ▸ congrArg f k)
    simp [clear, vx, vy, fx, fy, rest, fm, inv, e]
  · intro v no; by_cases m : v ∈ S
    · by_cases eq : v = x ∨ v = y
      · simp [clear, eq]
      · exact (no (by simp_all [rest])).elim
    · simp [clear, h.2 v m]
omit [DecidableEq V] [Fintype V] in
private lemma forced_value {S : Finset V} {x y} (hx : x ∈ S) (hy : y ∈ S)
    (bridge : (part G S).IsBridge s((⟨x, hx⟩ : S), (⟨y, hy⟩ : S)))
    {f g : V → V} (hf : Valid G S f) (hg : Valid G S g) (xy : f x = y) : g x = y := by
  classical
  let M := pmEquiv G S ⟨f, hf⟩; let N := pmEquiv G S ⟨g, hg⟩
  exact (pm_adj G S ⟨g, hg⟩ ⟨x, hx⟩ ⟨y, hy⟩).mp
    (bridge_forced _ M.prop N.prop bridge ((pm_adj ..).mpr xy))
omit [Fintype V] in
private lemma rigid_step {S : Finset V} {x y} (hx : x ∈ S) (hy : y ∈ S) (adj : G.Adj x y) :
    rigid G (rest S x y) ↔ ∃! f, Valid G S f ∧ f x = y := by
  constructor
  · rintro ⟨f, hf, uniq⟩; let g := install x y f; have valid := install_ok G hx hy adj hf
    refine ⟨g, ⟨valid, by simp [g, install]⟩, ?_⟩; intro k hk
    have back := uniq (clear x y k) (clear_ok G hx hk.1 hk.2)
    have yx : k y = x := hk.2 ▸ (hk.1.1 _ hx).2.1
    funext v; have h := congrFun back v
    by_cases vx : v = x <;> by_cases vy : v = y <;> simp_all [g, install, clear, adj.ne]
  · rintro ⟨g, ⟨hg, xy⟩, uniq⟩; refine ⟨clear x y g, clear_ok G hx hg xy, ?_⟩; intro f hf
    have eq := uniq _ (And.intro (install_ok G hx hy adj hf)
      (show install x y f x = y by simp [install]))
    funext v; have h := congrFun eq v
    by_cases vx : v = x <;> by_cases vy : v = y <;> simp_all [install, clear, adj.ne, rest, hf.2]

omit [DecidableEq V] [Fintype V] in
private lemma rigid_empty : rigid G ∅ :=
  ⟨id, ⟨fun _ h => (notMem_empty _ h).elim, fun _ _ => rfl⟩,
    fun _ h => funext fun _ => h.2 _ (notMem_empty _)⟩
omit [Fintype V] in
private lemma peel_reverse {S : Finset V} {x y} (hx : x ∈ S) (hy : y ∈ S) (adj : G.Adj x y)
    (br : (part G S).IsBridge s((⟨x, hx⟩ : S), (⟨y, hy⟩ : S)))
    (tail : rigid G (rest S x y)) : rigid G S := by
  obtain ⟨f, ⟨vf, xy⟩, one⟩ := (rigid_step G hx hy adj).mp tail
  exact ⟨f, vf, fun g hg => one g ⟨hg, forced_value G hx hy br vf hg xy⟩⟩
omit [Fintype V] in
private lemma peel_forward {S : Finset V} (non : S.Nonempty) (h : rigid G S) :
    ∃ (x y : S), G.Adj x.val y.val ∧ (part G S).IsBridge s(x, y) ∧
      rigid G (rest S x.val y.val) := by
  have _ : Nonempty S := ⟨⟨non.choose, non.choose_spec⟩⟩
  have uniq := (rigid_iff G S).mp h
  obtain ⟨f, valid, only⟩ := h; let M := pmEquiv G S ⟨f, valid⟩
  obtain ⟨x, y, xy, br⟩ := matched_bridge (part G S) M.prop (fun N hn => uniq.unique hn M.prop)
  refine ⟨x, y, M.val.adj_sub xy, br, (rigid_step G x.prop y.prop (M.val.adj_sub xy)).mpr ?_⟩
  exact ⟨f, ⟨valid, (pm_adj ..).mp xy⟩, fun g hg => only g hg.1⟩

/-- **Residual bridge test.** Verify that both endpoints survive, that they are
adjacent, and that deleting only their joining edge disconnects them in the currently
induced graph. A nonedge is never accepted, even when its endpoints were already disconnected.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for the recursive bridge construction. -/
@[expose] public def bridgeCheck [DecidableRel G.Adj] (S : Finset V) (x y : V) : Bool :=
  if hx : x ∈ S then if hy : y ∈ S then
    let a : S := ⟨x, hx⟩; let b : S := ⟨y, hy⟩
    decide (G.Adj x y ∧ ¬ ((G.induce (S : Set V)).deleteEdges {s(a, b)}).Reachable a b)
  else false else false
omit [Fintype V] in
private lemma check_iff [DecidableRel G.Adj] (S : Finset V) (x y : V) :
    bridgeCheck G S x y = true ↔ ∃ (hx : x ∈ S) (hy : y ∈ S),
       G.Adj x y ∧ (part G S).IsBridge s((⟨x, hx⟩ : S), (⟨y, hy⟩ : S)) := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [bridgeCheck, hx, hy, isBridge_iff, part]

/-- **Matched-bridge elimination certificate.** Read a list of pairs in order. Require a
bridge in the current graph, remove its two endpoints, and continue; the list must end exactly
when no vertices remain. Restrictions may be disconnected, so any order of processing their
components is allowed. The empty matching has the empty certificate.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4 and Remark 2.5, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for the recursive characterization credited there to Retoré. -/
@[expose] public def verify [DecidableRel G.Adj] : Finset V → List (V × V) → Bool
  | S, [] => decide (S = ∅)
  | S, (x, y) :: l => bridgeCheck G S x y && verify ((S.erase x).erase y) l
omit [Fintype V] in
private lemma cert_rigid [DecidableRel G.Adj] (S : Finset V) :
    rigid G S ↔ ∃ l, verify G S l = true := by
  constructor
  · intro h; by_cases empty : S = ∅
    · exact ⟨[], by simp [verify, empty]⟩
    obtain ⟨x, y, adj, br, tail⟩ := peel_forward G (nonempty_iff_ne_empty.mpr empty) h
    obtain ⟨l, pass⟩ := (cert_rigid (rest S x.val y.val)).mp tail
    exact ⟨(x.val, y.val) :: l,
      Bool.and_eq_true_iff.mpr ⟨(check_iff ..).mpr ⟨x.prop, y.prop, adj, br⟩, pass⟩⟩
  · rintro ⟨l, h⟩; induction l generalizing S with
    | nil => have eq : S = ∅ := of_decide_eq_true h; exact eq ▸ rigid_empty G
    | cons e es ih =>
      obtain ⟨x, y⟩ := e; obtain ⟨ok, pass⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hx, hy, adj, br⟩ := (check_iff ..).mp ok
      exact peel_reverse G hx hy adj br (ih _ pass)
termination_by S.card
decreasing_by exact lt_of_le_of_lt (card_erase_le ..) (card_erase_lt_of_mem x.prop)

omit [Fintype V] in
/-- **Recursive characterization of a unique perfect matching.** A graph on a surviving
set of vertices has exactly one perfect matching precisely when it admits a complete list
of matched-bridge deletions. This is an equivalence about actual perfect matchings, not just
a necessary test on edges or a test for at most one matching.

Source: Nenashev, [Theorem 1, p. 1](https://arxiv.org/pdf/1402.0949v1#page=1); Nguyễn, [Theorem 2.4 and Remark 2.5, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for the recursive construction. -/
public theorem unique_iff_certificate [DecidableRel G.Adj] (S : Finset V) :
    (∃! M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) ↔ ∃ l, verify G S l = true :=
  (rigid_iff G S).symm.trans (cert_rigid G S)

omit [Fintype V] in
/-- **Exact length of a successful certificate.** Every verification step removes two
distinct surviving vertices. A successful list therefore has twice its length equal to the
order of the graph it certifies.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for the recurrence by matched pairs. -/
public theorem size_certificate [DecidableRel G.Adj] {S : Finset V} {l} (ok : verify G S l = true) :
    2 * l.length = S.card := by
  induction l generalizing S with
  | nil => have empty : S = ∅ := of_decide_eq_true ok; simp [empty]
  | cons e es ih =>
    obtain ⟨x, y⟩ := e; obtain ⟨pass, h⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hx, hy, adj, _⟩ := (check_iff ..).mp pass
    have size := ih h; have yIn := mem_erase.mpr ⟨adj.ne.symm, hy⟩
    have d := card_erase_add_one hx; have d' := card_erase_add_one yIn
    simp only [List.length_cons]; omega

/-- **Finite search for a matched-bridge certificate.** Return true if the empty remainder
can be reached within the specified number of pair deletions. Search is over eligible pairs;
it is not sound to assume that every bridge must be in a matching. No complexity bound is
asserted for this exhaustive version.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for the structural criterion used by the search. -/
@[expose] public def search [DecidableRel G.Adj] : ℕ → Finset V → Bool
  | 0, S => decide (S = ∅)
  | k + 1, S => if S = ∅ then true else
      decide (∃ x ∈ S, ∃ y ∈ S, bridgeCheck G S x y = true ∧ search k ((S.erase x).erase y) = true)
omit [Fintype V] in
private lemma search_iff [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    search G k S = true ↔ ∃ l, verify G S l = true ∧ l.length ≤ k := by
  induction k generalizing S with
  | zero => simp [search, List.length_eq_zero_iff, verify]
  | succ k ih =>
    by_cases empty : S = ∅
    · subst S; exact ⟨fun _ => ⟨[], rfl, Nat.zero_le _⟩, fun _ => by simp [search]⟩
    rw [search, ite_eq_right empty, decide_eq_true_eq]; constructor
    · rintro ⟨x, _, y, _, h, tail⟩; obtain ⟨l, ok, len⟩ := (ih _).mp tail
      exact ⟨(x, y) :: l, Bool.and_eq_true_iff.mpr ⟨h, ok⟩, by simp; omega⟩
    · rintro ⟨_ | ⟨⟨x, y⟩, l⟩, h, le⟩
      · exact (empty (of_decide_eq_true h)).elim
      · obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨hx, hy, _⟩ := (check_iff ..).mp ok
        exact ⟨x, hx, y, hy, ok, (ih _).mpr ⟨l, tail, by simpa using le⟩⟩

omit [Fintype V] in
/-- **Soundness and completeness of uniqueness search.** Half the residual order suffices
as a search depth. A positive decision means exactly one perfect matching exists, whereas
zero and multiple perfect matchings both give a negative result.

Source: Kotzig's theorem as stated by Nenashev, [Theorem 1, p. 1](https://arxiv.org/pdf/1402.0949v1#page=1); Nguyễn, [Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6). -/
public theorem search_spec [DecidableRel G.Adj] (S : Finset V) :
    search G (S.card / 2) S = true ↔
      ∃! M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching := by
  rw [search_iff, unique_iff_certificate]; constructor
  · rintro ⟨l, ok, _⟩; exact ⟨l, ok⟩
  · rintro ⟨l, ok⟩; exact ⟨l, ok, by have := size_certificate G ok; omega⟩

private abbrev PM (G : SimpleGraph V) := {M : G.Subgraph // M.IsPerfectMatching}

private abbrev Partner (G : SimpleGraph V) := {f : V → V // ∀ x, f (f x) = x ∧ G.Adj x (f x)}

private noncomputable def partnerEquiv (G : SimpleGraph V) : Partner G ≃ PM G where
  toFun f := ⟨_, perfect G f.prop⟩
  invFun M := ⟨mate G M.prop, fun x => ⟨mate_mate G M.prop x, M.val.adj_sub (matched G M.prop x)⟩⟩
  left_inv f :=
    Subtype.ext (funext fun x =>
      (perfect G f.prop).1.eq_of_adj_left (matched G (perfect G f.prop) x) rfl)
  right_inv M := by
    apply Subtype.ext; apply Subgraph.ext
    · exact (Set.eq_univ_of_forall M.prop.2).symm
    · funext x y; apply propext
      exact ⟨fun k => (show mate G M.prop x = y from k) ▸ matched G M.prop x,
        fun e => M.prop.1.eq_of_adj_left (matched G M.prop x) e⟩

private def splitPartners (G : SimpleGraph V) :
    Partner G ≃ (∀ c : G.ConnectedComponent, Partner c.toSimpleGraph) := by
  let split (f : Partner G) (c : G.ConnectedComponent) (v : c) : c :=
    ⟨f.val v.val, (c.mem_supp_congr_adj (f.prop v.val).2).mp v.prop⟩
  let join (p : ∀ c : G.ConnectedComponent, Partner c.toSimpleGraph) (v : V) : V :=
    ((p (G.connectedComponentMk v)).val ⟨v, rfl⟩).val
  have value (p) (c : G.ConnectedComponent) (v : c) : join p v.val = ((p c).val v).val := by
    rcases v with ⟨v, hv⟩; change G.connectedComponentMk v = c at hv; subst c; rfl
  refine ⟨fun f c => ⟨split f c, fun v => ⟨Subtype.ext (f.prop v.val).1, (f.prop v.val).2⟩⟩,
    fun p => ⟨join p, ?_⟩, fun _ => rfl, ?_⟩
  · intro v; let c := G.connectedComponentMk v; let z : c := ⟨v, rfl⟩
    change join p ((p c).val z).val = v ∧ G.Adj v ((p c).val z).val
    rw [value, ((p c).prop z).1]; exact ⟨rfl, ((p c).prop z).2⟩
  · intro p; funext c; apply Subtype.ext; funext v; apply Subtype.ext; exact value p c v

/-- **Perfect matchings split componentwise.** Restriction and assembly give a bijection
between perfect matchings of a graph and independent choices of a perfect matching on each
actual Mathlib connected component. This applies to the disconnected remainder at every
bridge deletion, including components with no perfect matching.

Source: Nguyễn, [§2.2, Theorem 2.4, disjoint union clause, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the equivalence records all choices of matchings. -/
public noncomputable def componentEquiv (G : SimpleGraph V) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃
    (∀ c : G.ConnectedComponent, {N : c.toSimpleGraph.Subgraph // N.IsPerfectMatching}) :=
  (partnerEquiv G).symm.trans
    ((splitPartners G).trans (Equiv.piCongrRight fun c => partnerEquiv c.toSimpleGraph))

omit [DecidableEq V] [Fintype V] in
/-- **Edges of a component restriction.** The componentwise matching assigned by the
bijection contains exactly those ambient matching edges whose endpoints lie in that component.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6),
for disjoint union of matched graphs. The edge identity describes the restriction map here. -/
public theorem componentEquiv_apply_adj (G : SimpleGraph V)
    (M : {N : G.Subgraph // N.IsPerfectMatching}) (c : G.ConnectedComponent) (x y : c) :
    ((componentEquiv G M) c).val.Adj x y ↔ M.val.Adj x.val y.val := by
  change (⟨mate G M.prop x.val, _⟩ : c) = y ↔ _
  rw [Subtype.ext_iff]
  exact ⟨fun eq => eq ▸ matched G M.prop x.val,
    fun adj => M.prop.1.eq_of_adj_left (matched G M.prop x.val) adj⟩

/-- **Matching counts multiply across connected components.** Counting the component
bijection gives the product of the perfect matching counts. An empty component family has
product one; a component with no perfect matching makes the product zero.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for disjoint unions; this is the cardinality form of componentwise assembly. -/
public theorem count_components (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card {M : G.Subgraph // M.IsPerfectMatching} =
    ∏ c : G.ConnectedComponent, Nat.card {N : c.toSimpleGraph.Subgraph // N.IsPerfectMatching} := by
  classical rw [Nat.card_congr (componentEquiv G), Nat.card_pi]

private lemma one_iff {α : Type*} (p : α → Prop) : Nat.card (Subtype p) = 1 ↔ ∃! a, p a := by
  rw [Nat.card_eq_one_iff_unique]; constructor
  · rintro ⟨ss, ⟨a, ha⟩⟩
    exact ⟨a, ha, fun b hb => congrArg Subtype.val (ss.elim (⟨b, hb⟩ : Subtype p) ⟨a, ha⟩)⟩
  · rintro ⟨a, ha, one⟩
    exact ⟨⟨fun b c => Subtype.ext ((one b.val b.prop).trans (one c.val c.prop).symm)⟩,
      ⟨⟨a, ha⟩⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- **Uniqueness is componentwise.** A unique perfect matching exists exactly when every
connected component has one. Hence after deleting a matched bridge's two endpoints, the
remaining connected components may be certified in any order, independently of one another.

Source: Nguyễn, [§2.2, Theorem 2.4 and Remark 2.5, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6). -/
public theorem unique_components [Finite V] (G : SimpleGraph V) :
    (∃! M : G.Subgraph, M.IsPerfectMatching) ↔
    ∀ c : G.ConnectedComponent, ∃! N : c.toSimpleGraph.Subgraph, N.IsPerfectMatching := by
  classical
  let _ := Fintype.ofFinite V
  simp_rw [← one_iff]; rw [count_components]; constructor
  · intro h c; exact Nat.dvd_one.mp (h ▸ dvd_prod_of_mem _ (mem_univ c))
  · intro h; exact prod_eq_one fun c _ => h c

omit [DecidableEq V] in
private lemma whole (G : SimpleGraph V) :
    rigid G univ ↔ ∃! M : G.Subgraph, M.IsPerfectMatching := by
  let e : Sol G univ ≃ Partner G := Equiv.subtypeEquivRight fun f => by
    simp only [Valid, Fits, mem_univ, true_and, forall_const, not_true_eq_false,
      false_implies, implies_true, and_true]
  exact equiv_unique (e.trans (partnerEquiv G))

/-- **Whole-graph recognition by successive matched bridges.** Without first supplying a
matching or an elimination order, the finite search decides existence of exactly one Mathlib
perfect matching. Disconnected graphs and the empty vertex type are included.

Source: Kotzig's theorem in Nenashev, [Theorem 1, p. 1](https://arxiv.org/pdf/1402.0949v1#page=1), and Nguyễn, [Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6). -/
public theorem recognize [DecidableRel G.Adj] :
    search G (Fintype.card V / 2) univ = true ↔ ∃! M : G.Subgraph, M.IsPerfectMatching := by
  rw [← card_univ (α := V), search_spec, ← rigid_iff, whole]

omit [Fintype V] in
private lemma readback [DecidableRel G.Adj] {S : Finset V} {l} (pass : verify G S l = true)
    {f} (hf : Valid G S f) :
    ∀ u v, s(u, v) ∈ l.map (fun p => s(p.1, p.2)) ↔ u ∈ S ∧ f u = v := by
  induction l generalizing S f with
  | nil => have eq : S = ∅ := of_decide_eq_true pass; simp [eq]
  | cons e l ih =>
    obtain ⟨x, y⟩ := e; obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨hx, hy, adj, br⟩ := (check_iff ..).mp ok
    obtain ⟨g, ⟨vg, gxy⟩, _⟩ := (rigid_step G hx hy adj).mp ((cert_rigid ..).mpr ⟨l, tail⟩)
    have xy := forced_value G hx hy br vg hf gxy; have yx : f y = x := xy ▸ (hf.1 x hx).2.1
    intro u v
    simp only [List.map_cons, List.mem_cons, Sym2.eq_iff, ih tail (clear_ok G hx hf xy), mem_erase]
    by_cases ux : u = x <;> by_cases uy : u = y <;>
      simp_all [clear, adj.ne, and_comm, eq_comm (a := v)]

omit [Fintype V] in
/-- **Reading matching edges on a certified residual set.** A complete certificate for a
finite surviving vertex set describes the edges of its induced graph's unique perfect
matching. The pairs in the list still use vertices of the original graph.

Source: Nguyễn, [§2.2, Theorem 2.4 and Remark 2.5, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6),
for the matched-pair decomposition. The residual edge readback is proved here. -/
public theorem certificate_edges_induce [DecidableRel G.Adj] {S : Finset V} {l}
    (ok : verify G S l = true) {M : (G.induce (S : Set V)).Subgraph} (p : M.IsPerfectMatching)
    (x y : S) : M.Adj x y ↔ s(x.val, y.val) ∈ l.map (fun z => s(z.1, z.2)) := by
  let a := (pmEquiv G S).symm ⟨M, p⟩
  have eq : pmEquiv G S a = ⟨M, p⟩ := (pmEquiv G S).apply_symm_apply _
  have adj := pm_adj G S a x y
  rw [eq] at adj
  exact adj.trans ((readback G ok a.prop x.val y.val).trans (and_iff_right x.prop)).symm

/-- **Reading the unique matching from a certificate.** The certificate's unordered pairs are
exactly the edges of the unique perfect matching. The order certifies bridge deletions; it
is not part of the resulting matching.

Source: Nguyễn, [§2.2, Theorem 2.4 and Remark 2.5, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), for decomposition of a graph equipped with its matching. -/
public theorem certificate_edges [DecidableRel G.Adj] {l} (ok : verify G univ l = true)
    {M : G.Subgraph} (p : M.IsPerfectMatching) (x y : V) :
    M.Adj x y ↔ s(x, y) ∈ l.map (fun z => s(z.1, z.2)) := by
  have valid : Valid G univ (mate G p) :=
    ⟨fun v _ => ⟨mem_univ _, mate_mate .., M.adj_sub (matched ..)⟩, by simp⟩
  rw [readback G ok valid, and_iff_right (mem_univ _)]
  exact ⟨fun h => p.1.eq_of_adj_left (matched ..) h, fun eq => eq ▸ matched ..⟩

end SimpleGraph.Kotzig
