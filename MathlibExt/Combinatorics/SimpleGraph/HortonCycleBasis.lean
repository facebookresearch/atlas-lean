/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel

/-!
# Horton's shortest-path-tree cycle candidates

All vectors have unordered edge coordinates. Over the binary field, traversing a common
path twice cancels its coordinates; the shared stem of the two root paths is not charged.
-/
namespace SimpleGraph.Horton
open Finset Submodule
open scoped NNReal
variable {V : Type*} {G T : SimpleGraph V} [DecidableEq V]
private abbrev Vec (V : Type*) := Sym2 V → ZMod 2
private abbrev unitEdge (e : Sym2 V) : Vec V := fun j => if j = e then 1 else 0
private abbrev listVec (l : List (Sym2 V)) : Vec V := (l.map unitEdge).sum

/-- **Binary incidence vector of a walk.** At each unordered pair record the parity of
the number of traversals. In a simple cycle the vector is exactly the edge indicator.

Source: Borradaile, Chambers, Fox and Nayyeri, [*Minimum cycle and homology bases of surface embedded graphs*, §1.1, p. 1](https://arxiv.org/pdf/1607.05112v1#page=2), for the binary cycle space. -/
@[expose] public def vector {x y : V} (p : G.Walk x y) : Sym2 V → ZMod 2 :=
  (p.edges.map fun a e => if e = a then (1 : ZMod 2) else 0).sum

/-- **Cost of a weighted walk.** Add the nonnegative real weights of its successive edges,
with multiplicity. Arbitrary weights, including zero and ties, are allowed.

Source: Borradaile et al., [§1.1, p. 1 and §5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9), for weighted paths and cycle bases. -/
@[expose] public def cost (w : Sym2 V → ℝ≥0) {x y : V} (p : G.Walk x y) := (p.edges.map w).sum

/-- **Weight of a binary cycle vector.** Sum the edge weights on its support. A coordinate
that canceled does not contribute to the weight.

Source: Borradaile et al., [§1.1, p. 1](https://arxiv.org/pdf/1607.05112v1#page=2), for total cycle weight. -/
@[expose] public def weight [Fintype V] (w : Sym2 V → ℝ≥0) (v : Sym2 V → ZMod 2) :=
  ∑ e, if v e = 0 then 0 else w e

private lemma list_cons (e : Sym2 V) (l) : listVec (e :: l) = unitEdge e + listVec l := by
  simp [listVec]
private lemma vec_cons {x y z : V} (xy : G.Adj x y) (p : G.Walk y z) :
    vector (.cons xy p) = unitEdge s(x, y) + vector p := by simp [vector]
private lemma vec_concat {x y z : V} (p : G.Walk x y) (yz : G.Adj y z) :
    vector (p.concat yz) = vector p + unitEdge s(y, z) := by simp [vector]
private lemma val_nodup (l : List (Sym2 V)) (hl : l.Nodup) (e : Sym2 V) :
    listVec l e = if e ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [listVec]
  | cons a l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp hl
    by_cases eq : e = a
    · subst e; simp [list_cons, unitEdge, ih nd, out]
    · simp [list_cons, unitEdge, ih nd, eq]
private lemma val_absent {l : List (Sym2 V)} {e} (no : e ∉ l) : listVec l e = 0 := by
  induction l with
  | nil => simp [listVec]
  | cons a l ih => simp only [List.mem_cons, not_or] at no; simp [list_cons, unitEdge, no, ih no.2]
omit [DecidableEq V] in
private lemma weight_add [Fintype V] (w : Sym2 V → ℝ≥0) (a b : Vec V) :
    weight w (a + b) ≤ weight w a + weight w b := by
  unfold weight; rw [← sum_add_distrib]; apply sum_le_sum; intro e _
  simp only [Pi.add_apply]; have pos : 0 ≤ w e := bot_le; split_ifs <;> grind
private lemma unit_weight [Fintype V] (w : Sym2 V → ℝ≥0) (e) : weight w (unitEdge e) = w e := by
  classical simp [weight, unitEdge]
private lemma vec_le [Fintype V] (w : Sym2 V → ℝ≥0) {x y : V} (p : G.Walk x y) :
    weight w (vector p) ≤ cost w p := by
  induction p with
  | nil => simp [vector, weight, cost]
  | @cons a b c h p ih =>
    rw [vec_cons]; exact (weight_add ..).trans (by
      rw [unit_weight]; simpa [cost] using add_le_add (le_refl (w s(a, b))) ih)
private lemma trail_weight [Fintype V] (w : Sym2 V → ℝ≥0) {x y : V} (p : G.Walk x y)
    (hp : p.IsTrail) : weight w (vector p) = cost w p := by
  classical
  unfold weight vector cost; simp_rw [val_nodup _ hp.edges_nodup]
  have aux (l : List (Sym2 V)) (hl : l.Nodup) : (∑ e ∈ l.toFinset, w e) = (l.map w).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.nodup_cons.mp hl, ih (List.nodup_cons.mp hl).2]
  rw [← aux _ hp.edges_nodup]
  have filt : p.edges.toFinset = univ.filter (fun e => e ∈ p.edges) := by ext; simp
  rw [filt, sum_filter]; apply sum_congr rfl; intro e _; by_cases he : e ∈ p.edges <;> simp [he]

/-- **Cycle space of the graph.** The subspace spanned over the binary field by the edge
indicators of its simple cycles. Vectors use unordered pairs on the full vertex type;
nonedges always have zero coordinates.

Source: Borradaile et al., [§1.1, p. 1](https://arxiv.org/pdf/1607.05112v1#page=2). -/
public def space (G : SimpleGraph V) :=
  span (ZMod 2) {v | ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ vector p = v}

/-- **Shortest-path spanning trees for a weighted graph.** For each root choose a tree on
the entire vertex type, contained in the graph. The unique tree path from its root to each
vertex must be no more expensive than any graph walk between the same ends. Shortest paths
need not be unique in the original graph.

Source: Borradaile et al., [§5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9), for the shortest-path-tree Horton family. -/
public structure Trees (G : SimpleGraph V) (w : Sym2 V → ℝ≥0) where
  /-- Spanning graph chosen at each root. -/
  tree : V → SimpleGraph V
  /-- Its edges belong to the input. -/
  sub : ∀ r, tree r ≤ G
  /-- Each chosen graph is a tree. -/
  isTree : ∀ r, (tree r).IsTree
  /-- Every root path in this tree realizes shortest cost. -/
  shortest : ∀ r x (p : (tree r).Walk r x), p.IsPath → ∀ q : G.Walk r x, cost w p ≤ cost w q

private noncomputable def path (ht : T.IsTree) (x y : V) : T.Walk x y :=
  (ht.existsUnique_path x y).choose
omit [DecidableEq V] in
private lemma path_ok (ht : T.IsTree) (x y : V) : (path ht x y).IsPath :=
  (ht.existsUnique_path x y).choose_spec.1
omit [DecidableEq V] in
private lemma twice (a : Vec V) : a + a = 0 := by ext i; exact CharTwo.add_self_eq_zero _
private lemma path_step (ht : T.IsTree) (r : V) {x y} (xy : T.Adj x y) :
    vector (path ht r x) + unitEdge s(x, y) = vector (path ht r y) := by
  classical
  by_cases hx : x ∈ (path ht r y).support
  · rw [ht.isAcyclic.path_concat (path_ok ht r x) (path_ok ht r y) xy hx, vec_concat]
  · have comp := (path_ok ht r y).concat hx xy.symm
    have eq : path ht r x = (path ht r y).concat xy.symm :=
      (ht.existsUnique_path r x).unique (path_ok ..) comp
    rw [eq, vec_concat, Sym2.eq_swap (a := y) (b := x), add_assoc, twice, add_zero]
private lemma path_sum (ht : T.IsTree) (r : V) {x y} (p : T.Walk x y) :
    vector (path ht r x) + vector p = vector (path ht r y) := by
  induction p with
  | nil => simp [vector]
  | cons h p ih => rw [vec_cons, ← add_assoc, path_step ht r h, ih]

/-- **The Horton vector of a root and an edge.** Add the two root-path vectors and the
single edge over the binary field. Its support excludes the common stem. It is zero for a
tree edge and is a simple fundamental cycle for every other graph edge.

Source: J. D. Horton's construction as described by Borradaile et al., [§5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9). -/
public noncomputable def chord {w} (P : Trees G w) (r x y : V) : Sym2 V → ZMod 2 :=
  vector (path (P.isTree r) r x) + unitEdge s(x, y) + vector (path (P.isTree r) r y)
private lemma chord_swap {w} (P : Trees G w) (r x y : V) : chord P r x y = chord P r y x := by
  unfold chord; rw [Sym2.eq_swap (a := x) (b := y)]; abel
private lemma tree_zero {w} (P : Trees G w) (r : V) {x y} (h : (P.tree r).Adj x y) :
    chord P r x y = 0 := by rw [chord, path_step _ _ h, twice]
private lemma chord_path {w} (P : Trees G w) (r : V) {x y} (xy : G.Adj x y)
    (out : ¬(P.tree r).Adj x y) :
    let q := path (P.isTree r) y x
    let p := Walk.cons xy (q.mapLe (P.sub r))
    p.IsCycle ∧ vector p = chord P r x y := by
  let q := path (P.isTree r) y x
  have nd : s(x, y) ∉ q.edges := fun he => out (q.edges_subset_edgeSet he)
  refine ⟨(Walk.cons_isCycle_iff ..).mpr ⟨(path_ok (P.isTree r) y x).mapLe (P.sub r), ?_⟩, ?_⟩
  · simpa only [Walk.edges_mapLe_eq_edges] using nd
  · rw [vec_cons]; have eq : vector (q.mapLe (P.sub r)) = vector q := by simp [vector]
    rw [eq, chord, ← path_sum (P.isTree r) r q]
    generalize vector (path (P.isTree r) r y) = v
    calc _ = (v + v) + (unitEdge s(x, y) + vector q) := by rw [twice, zero_add]
         _ = _ := by abel

private lemma simple_chord {w} (P : Trees G w) (r : V) {x y} (xy : G.Adj x y)
    (out : ¬(P.tree r).Adj x y) :
    ∃ p : G.Walk x x, p.IsCycle ∧ vector p = chord P r x y := ⟨_, chord_path P r xy out⟩

/-- **Unit length of a fundamental cycle.** For an edge outside the tree chosen at $r$,
its fundamental cycle has unit weight equal to one plus the distance between the endpoints
inside that tree. The tree may have been chosen with different edge weights.

Source: Kavitha et al., [§4, proof of Theorem 4.12, p. 218](https://page.math.tu-berlin.de/~moehring/adm3/adm3-2015/paperKreisbasen.pdf#page=20),
for the length of a fundamental cycle of a non-tree edge. -/
public theorem unit_chord_weight [Fintype V] {w} (P : Trees G w) (r : V) {x y} (xy : G.Adj x y)
    (out : ¬(P.tree r).Adj x y) :
    weight (fun _ => 1) (chord P r x y) = (((P.tree r).dist x y + 1 : ℕ) : ℝ≥0) := by
  let q := path (P.isTree r) y x
  let p := Walk.cons xy (q.mapLe (P.sub r))
  obtain ⟨cyc, eq⟩ := chord_path P r xy out
  change p.IsCycle at cyc
  change vector p = _ at eq
  obtain ⟨a, ha, dist⟩ := (P.isTree r).connected.exists_path_of_dist y x
  have same : q = a := ((P.isTree r).existsUnique_path y x).unique (path_ok ..) ha
  have len : q.length = (P.tree r).dist x y := by rw [same, dist, SimpleGraph.dist_comm]
  rw [← eq, trail_weight _ p cyc.isTrail]
  simp [cost, p, len, add_comm]

/-- **Horton's candidate family.** Take one fundamental cycle for each root and edge not in
that root's shortest-path tree, discarding duplicate binary vectors. It is not restricted
to a fundamental basis of any single tree.

Source: Borradaile et al., [§1.1, p. 1 and §5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9), crediting Horton. -/
public def candidates {w} (P : Trees G w) : Set (Sym2 V → ZMod 2) :=
  {v | ∃ r x y, G.Adj x y ∧ ¬(P.tree r).Adj x y ∧ chord P r x y = v}
private lemma candidates_le {w} (P : Trees G w) : candidates P ⊆ space G := by
  rintro _ ⟨r, x, y, xy, out, rfl⟩
  obtain ⟨p, hp, eq⟩ := simple_chord P r xy out; exact subset_span ⟨x, p, hp, eq⟩
private abbrev light [Fintype V] {w} (P : Trees G w) (L : ℝ≥0) :=
  {v | v ∈ candidates P ∧ weight w v ≤ L}

private lemma step_bound [Fintype V] {w} (P : Trees G w) {r x y} (p : G.Walk r x) (q : G.Walk y r) :
    weight w (chord P r x y) ≤ cost w p + w s(x, y) + cost w q := by
  have h₁ := P.shortest _ _ _ (path_ok (P.isTree r) r x) p
  have h₂ := P.shortest _ _ _ (path_ok (P.isTree r) r y) q.reverse
  rw [show cost w q.reverse = cost w q by simp [cost, List.map_reverse]] at h₂
  unfold chord; apply (weight_add ..).trans
  exact add_le_add ((weight_add ..).trans (add_le_add ((vec_le ..).trans h₁)
    (le_of_eq (unit_weight ..)))) ((vec_le ..).trans h₂)

private lemma telescope [Fintype V] {w} (P : Trees G w) (r : V) {x z} (q : G.Walk x z)
    (p : G.Walk r x)
    (tail : G.Walk z r) (L : ℝ≥0) (budget : cost w p + cost w q + cost w tail ≤ L) :
    vector (path (P.isTree r) r x) + vector q + vector (path (P.isTree r) r z) ∈
      span (ZMod 2) (light P L) := by
  induction q with
  | nil => change _ + (0 : Vec V) + _ ∈ _; rw [add_zero, twice]; exact zero_mem _
  | @cons x y z xy q ih =>
    have bd : cost w p + w s(x, y) + cost w (q.append tail) ≤ L := by
      simpa [cost, add_assoc] using budget
    have step : chord P r x y ∈ span (ZMod 2) (light P L) := by
      by_cases inside : (P.tree r).Adj x y
      · rw [tree_zero P _ inside]; exact zero_mem _
      · exact subset_span ⟨⟨r, x, y, xy, inside, rfl⟩, (step_bound P p _).trans bd⟩
    have later := ih (p.concat xy) tail (by simpa [cost, add_assoc] using budget)
    have add := (span (ZMod 2) (light P L)).add_mem step later
    rw [vec_cons]; convert add using 1
    unfold chord
    generalize vector (path (P.isTree r) r y) = v
    calc _ = _ + (v + v) := (add_zero _).symm.trans (congrArg (_+·) (twice v).symm)
         _ = _ := by abel

/-- **Threshold decomposition of a closed walk.** Its parity vector lies in the span of
Horton candidates no heavier than the walk itself. This proof uses the walk's starting
vertex as root. For each edge its prefix and reversed suffix bound the two root path costs;
summing the resulting fundamental cycles cancels all intermediate root paths.

Source: Borradaile et al., [§1.1, p. 1 and §5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9), for Horton's shortest-path-tree construction; this is the threshold form. -/
public theorem closed_walk [Fintype V] {w} (P : Trees G w) {r} (p : G.Walk r r) :
    vector p ∈ span (ZMod 2) {v | v ∈ candidates P ∧ weight w v ≤ cost w p} := by
  have tr := telescope P r p .nil .nil (cost w p) (by simp [cost])
  have eq : vector (path (P.isTree r) r r) + vector p +
      vector (path (P.isTree r) r r) = vector p := by
    rw [add_right_comm, twice, zero_add]
  rwa [eq] at tr

private abbrev support [Fintype V] (v : Vec V) := univ.filter (fun e => v e ≠ 0)
private lemma supported {v : Vec V} (hv : v ∈ space G) {e : Sym2 V}
    (no : e ∉ G.edgeSet) : v e = 0 := by
  induction hv using span_induction with
  | mem v m =>
    obtain ⟨x, p, _, rfl⟩ := m; exact val_absent (fun he => no (p.edges_subset_edgeSet he))
  | zero => rfl
  | add _ _ _ _ a b => simp_all
  | smul _ _ _ a => simp_all
private noncomputable def potential (S : Set V) (x : V) : ZMod 2 := by
  classical exact if x ∈ S then 1 else 0
private noncomputable def crosses (S : Set V) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun x y => potential S x - potential S y, by
    intro x y; dsimp; rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]⟩
private noncomputable def flux [Fintype V] (S : Set V) (v : Vec V) := ∑ e, crosses S e * v e
private lemma flux_walk [Fintype V] (S : Set V) {x y : V} (p : G.Walk x y) :
    flux S (vector p) = potential S x - potential S y := by
  induction p with
  | nil => simp [flux, vector]
  | @cons x y z xy q ih =>
    rw [vec_cons]; unfold flux; simp only [Pi.add_apply, mul_add, sum_add_distrib]
    change _ + flux S (vector q) = _
    rw [ih]; simp [unitEdge, crosses]
private lemma flux_zero [Fintype V] {v : Vec V} (hv : v ∈ space G) (S : Set V) : flux S v = 0 := by
  induction hv using span_induction with
  | mem v m => obtain ⟨x, p, _, rfl⟩ := m; rw [flux_walk, sub_self]
  | zero => simp [flux]
  | add _ _ _ _ a b => simpa [flux, mul_add, sum_add_distrib] using congrArg₂ (·+·) a b
  | smul c z _ a =>
    simpa [flux, Finset.mul_sum, mul_left_comm, Pi.smul_apply, smul_eq_mul] using
      congrArg (c*·) a

omit [DecidableEq V] in
private lemma has_cycle [Fintype V] {v : Vec V} (off : ∀ e ∉ G.edgeSet, v e = 0)
    (cuts : ∀ S : Set V, flux S v = 0) (nz : v ≠ 0) :
    ∃ (r : V) (p : G.Walk r r), p.IsCycle ∧ ∀ e ∈ p.edges, v e ≠ 0 := by
  classical
  let H := fromEdgeSet {e | v e ≠ 0}
  have sub : H ≤ G := by intro x y xy; by_contra no; exact xy.1 (off _ no)
  by_contra! bad
  have ac : H.IsAcyclic := by
    intro r p hc; obtain ⟨e, he, zero⟩ := bad r (p.mapLe sub) (hc.mapLe sub)
    rw [Walk.edges_mapLe_eq_edges] at he; have inside := p.edges_subset_edgeSet he
    change e ∈ (fromEdgeSet _).edgeSet at inside; rw [edgeSet_fromEdgeSet] at inside
    exact inside.1 zero
  obtain ⟨e, ne⟩ : ∃ e, v e ≠ 0 := by simpa [funext_iff] using nz
  induction e with | h a b =>
    have ab : G.Adj a b := by by_contra no; exact ne (off _ no)
    have hab : H.Adj a b := ⟨ne, ab.ne⟩
    let D := H.deleteEdges {s(a, b)}; let S := {x | D.Reachable a x}
    have left : a ∈ S := Reachable.refl _
    have right : b ∉ S := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac hab)
    have one : crosses S s(a, b) = 1 := by simp [crosses, potential, left, right]
    have f := cuts S; unfold flux at f; rw [sum_eq_single s(a, b)] at f
    · rw [one, one_mul] at f; exact ne f
    · intro j _ other; by_cases zero : v j = 0
      · simp [zero]
      · induction j with | h x y =>
          have gxy : G.Adj x y := by by_contra no; exact zero (off _ no)
          have edge : D.Adj x y :=
            (deleteEdges_adj).mpr ⟨⟨zero, gxy.ne⟩, Set.notMem_singleton_iff.mpr other⟩
          have same : x ∈ S ↔ y ∈ S :=
            ⟨fun h => h.trans edge.reachable, fun h => h.trans edge.symm.reachable⟩
          simp [crosses, potential, same]
    · simp

omit [DecidableEq V] in
private lemma wt_mono [Fintype V] {v z : Vec V} (sub : support z ⊆ support v)
    (w : Sym2 V → ℝ≥0) : weight w z ≤ weight w v := by
  unfold weight; apply sum_le_sum; intro e _; by_cases h : z e = 0
  · simp [h]
  · have hv := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ e, h⟩))).2; simp [hv, h]
private lemma peel [Fintype V] {v : Vec V} {r} {p : G.Walk r r} (cyc : p.IsCycle)
    (inside : ∀ e ∈ p.edges, v e ≠ 0) :
    support (vector p) ⊆ support v ∧ support (v + vector p) ⊂ support v := by
  classical
  let c := vector p
  have val (e) : c e = if e ∈ p.edges then 1 else 0 := val_nodup _ cyc.isTrail.edges_nodup _
  have cs : support c ⊆ support v := by
    intro e he; simp only [mem_filter, mem_univ, true_and, val] at he ⊢; by_cases k : e ∈ p.edges
    · exact inside _ k
    · simp [k] at he
  have rs : support (v + c) ⊆ support v := by
    intro e he; by_contra k; have z : v e = 0 := by simpa [support] using k
    have zc : c e = 0 := by by_contra h; exact k (cs (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact (mem_filter.mp he).2 (by simp [z, zc])
  have strict : support (v + c) ⊂ support v := by
    obtain ⟨e, he⟩ :=
      List.exists_mem_of_ne_nil p.edges (show p.edges ≠ [] by simpa using cyc.not_nil)
    have one (a : ZMod 2) : a ≠ 0 → a = 1 := by decide +revert
    refine (ssubset_iff_of_subset rs).mpr ⟨e, mem_filter.mpr ⟨mem_univ _, inside _ he⟩, ?_⟩
    simp [support, val, he, one _ (inside _ he), CharTwo.add_self_eq_zero]
  exact ⟨cs, strict⟩

private lemma cuts_from_degrees [Fintype V] {v : Vec V} (off : ∀ e ∉ G.edgeSet, v e = 0)
    (even : ∀ x : V, ∑ e, (if x ∈ e then v e else 0) = 0) (S : Set V) : flux S v = 0 := by
  classical
  have eq : (∑ x ∈ S.toFinset, ∑ e, (if x ∈ e then v e else 0)) = flux S v := by
    rw [sum_comm]; apply sum_congr rfl; intro e _; induction e with | h a b =>
      by_cases same : a = b
      · subst b; have zero := off s(a, a) (by simp); simp [zero]
      · have split (x : V) : (if x ∈ s(a, b) then v s(a, b) else 0) =
            (if x = a then v s(a, b) else 0) + (if x = b then v s(a, b) else 0) := by
          by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [Sym2.mem_iff]
        simp_rw [split]; rw [sum_add_distrib]; by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
          simp [ha, hb, crosses, potential, CharTwo.add_self_eq_zero, CharTwo.neg_eq]
  rw [← eq]; simp [even]

/-- **The binary cycle space is exactly the even subgraphs.** A vector is a cycle-space
vector iff it vanishes off the graph and at every vertex its incident coordinates sum to
zero modulo two. Thus a competing basis vector may be disconnected or contain several
simple cycles. No connectedness hypothesis is needed for this identification.

Source: Borradaile et al., [§1.1, p. 1](https://arxiv.org/pdf/1607.05112v1#page=2), for the even-degree definition of the cycle space. -/
public theorem even_subgraphs [Fintype V] (v : Sym2 V → ZMod 2) :
    v ∈ space G ↔ (∀ e ∉ G.edgeSet, v e = 0) ∧ ∀ x : V, ∑ e, (if x ∈ e then v e else 0) = 0 := by
  classical
  constructor
  · intro hv; refine ⟨fun _ no => supported hv no, ?_⟩; intro x
    conv_rhs => rw [← flux_zero hv {x}]
    apply sum_congr rfl; intro e _; induction e with | h a b =>
      by_cases same : a = b
      · subst b; have zero := supported hv (e := s(a, a)) (by simp); simp [zero]
      · by_cases ha : a = x <;> by_cases hb : b = x <;>
          simp_all [Sym2.mem_iff, crosses, potential, eq_comm, CharTwo.neg_eq]
  · rintro ⟨off, even⟩; have cuts := cuts_from_degrees off even; clear even
    generalize num : (support v).card = n
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases zero : v = 0
      · rw [zero]; exact zero_mem _
      obtain ⟨r, p, cyc, inside⟩ := has_cycle (G := G) off cuts zero
      have hpc : vector p ∈ space G := subset_span ⟨r, p, cyc, rfl⟩
      obtain ⟨_, small⟩ := peel cyc inside
      have rem := ih _ (num ▸ card_lt_card small) (v := v + vector p)
        (fun e he => by simp [off e he, supported hpc he]) (fun S => by
          change (∑ e, crosses S e * (v e + vector p e)) = 0
          simpa [flux, mul_add, sum_add_distrib] using
            congrArg₂ (·+·) (cuts S) (flux_zero hpc S)) rfl
      have total := (space G).add_mem rem hpc; rwa [add_assoc, twice, add_zero] at total

private lemma at_level [Fintype V] {w} (P : Trees G w) (L : ℝ≥0) {v : Vec V}
    (hv : v ∈ space G) (lo : weight w v ≤ L) :
    v ∈ span (ZMod 2) (light P L) := by
  classical
  generalize eq : (support v).card = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases zero : v = 0
    · rw [zero]; exact zero_mem _
    obtain ⟨r, p, cyc, inside⟩ := has_cycle (fun _ no => supported hv no) (flux_zero hv) zero
    let c := vector p; obtain ⟨cs, strict⟩ := peel cyc inside
    have small : weight w c ≤ L := (wt_mono cs w).trans lo
    have pc : c ∈ span (ZMod 2) (light P L) := by
      have dec := closed_walk P p; apply span_mono (s := light P (cost w p)) _ dec
      exact fun z hz => ⟨hz.1, hz.2.trans ((trail_weight w p cyc.isTrail) ▸ small)⟩
    have vc := ih _ (eq ▸ card_lt_card strict)
      ((space G).add_mem hv (subset_span ⟨r, p, cyc, rfl⟩)) ((wt_mono strict.subset w).trans lo) rfl
    have total := (span (ZMod 2) (light P L)).add_mem vc pc
    rwa [add_assoc, twice, add_zero] at total

/-- **Horton's threshold theorem.** At each real nonnegative weight bound, the Horton
vectors up to that weight span exactly the same subspace as *all* binary cycle-space
vectors up to that weight, not just the simple ones. Ties may be resolved independently
between roots. The claim is about spans, not membership of every minimum cycle in the family.

Source: Kavitha et al., [§5.1, Lemma 5.2 and its proof, p. 219](https://page.math.tu-berlin.de/~moehring/adm3/adm3-2015/paperKreisbasen.pdf#page=21),
for the no-heavier circuit decomposition behind Horton’s criterion. The equality of spans
for all even subgraphs at each threshold is proved here. -/
public theorem threshold [Fintype V] {w} (P : Trees G w) (L : ℝ≥0) :
    span (ZMod 2) {v | v ∈ candidates P ∧ weight w v ≤ L} =
      span (ZMod 2) {v | v ∈ space G ∧ weight w v ≤ L} :=
  le_antisymm (span_mono (fun _ h => ⟨candidates_le P h.1, h.2⟩))
    (span_le.mpr (fun _ h => at_level P L h.1 h.2))

/-- **A binary cycle basis specified by a finite set.** Require independent vectors and
exact equality of their span with the graph cycle space. The vectors are not required to be
fundamental for one tree or even to be individually simple cycles.

Source: Borradaile et al., [§1.1, p. 1](https://arxiv.org/pdf/1607.05112v1#page=2). -/
public def IsCycleBasis (G : SimpleGraph V) (B : Finset (Sym2 V → ZMod 2)) : Prop :=
  LinearIndepOn (ZMod 2) id (B : Set (Sym2 V → ZMod 2)) ∧
    span (ZMod 2) (B : Set (Sym2 V → ZMod 2)) = space G
private lemma basis_exists [Finite V] (G : SimpleGraph V) : ∃ B, IsCycleBasis G B := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨b, _, sp, ind⟩ := exists_linearIndependent (ZMod 2) (space G : Set (Vec V))
  refine ⟨b.toFinset, ?_⟩; unfold IsCycleBasis
  rw [Set.coe_toFinset, sp, Submodule.span_eq]; exact ⟨ind, rfl⟩

private lemma improve [Fintype V] {w : Sym2 V → ℝ≥0} {H : Set (Vec V)} (sub : H ⊆ space G)
    (rich : ∀ b ∈ space G, b ∈ span (ZMod 2) {v | v ∈ H ∧ weight w v ≤ weight w b})
    (B : Finset (Vec V)) (hb : IsCycleBasis G B) {b} (mem : b ∈ B) :
    ∃ c ∈ H, c ∉ B.erase b ∧ weight w c ≤ weight w b ∧ IsCycleBasis G (insert c (B.erase b)) := by
  classical
  let D := B.erase b; have old : insert b D = B := insert_erase mem
  have indep := hb.1; rw [← old, coe_insert, linearIndepOn_id_insert
    (show b ∉ (D : Set _) from by simp [D])] at indep
  have inSpace : b ∈ space G := hb.2 ▸ subset_span mem
  have rep := rich b inSpace
  obtain ⟨c, hc, out⟩ : ∃ c ∈ {v | v ∈ H ∧ weight w v ≤ weight w b},
      c ∉ span (ZMod 2) (D : Set _) := by
    by_contra! bad; exact indep.2 ((span_le.mpr bad) rep)
  have fresh : c ∉ D := fun h => out (subset_span h)
  have whole : c ∈ span (ZMod 2) (insert b (D : Set _)) := by
    rw [← coe_insert, old, hb.2]; exact sub hc.1
  have recover := mem_span_insert_exchange whole out
  refine ⟨c, hc.1, fresh, hc.2, ?_, ?_⟩
  · rw [coe_insert, linearIndepOn_id_insert fresh]; exact ⟨indep.1, out⟩
  · rw [← hb.2]; change span (ZMod 2) (↑(insert c D) : Set (Vec V)) = _
    conv_rhs => rw [← old]
    simp only [coe_insert]; apply le_antisymm
    · apply span_le.mpr
      exact Set.insert_subset whole (fun _ h => subset_span (Set.mem_insert_of_mem _ h))
    · apply span_le.mpr
      exact Set.insert_subset recover (fun _ h => subset_span (Set.mem_insert_of_mem _ h))

private lemma min_family [Fintype V] {w : Sym2 V → ℝ≥0} {H : Set (Vec V)} (sub : H ⊆ space G)
    (rich : ∀ b ∈ space G, b ∈ span (ZMod 2) {v | v ∈ H ∧ weight w v ≤ weight w b}) :
    ∃ B : Finset (Sym2 V → ZMod 2),
    IsCycleBasis G B ∧ (B : Set (Sym2 V → ZMod 2)) ⊆ H ∧
      ∀ D, IsCycleBasis G D → ∑ c ∈ B, weight w c ≤ ∑ c ∈ D, weight w c := by
  classical
  let U := univ.filter (IsCycleBasis G); obtain ⟨B₀, base⟩ := basis_exists G
  let costB (B : Finset (Vec V)) := ∑ c ∈ B, weight w c
  obtain ⟨A, aU, amin⟩ := U.exists_min_image costB ⟨B₀, mem_filter.mpr ⟨mem_univ _, base⟩⟩
  let M := U.filter fun D => costB D = costB A
  let misses (D : Finset (Vec V)) := D.filter fun x => x ∉ H
  obtain ⟨B, bM, bmin⟩ := M.exists_min_image (fun D => (misses D).card)
    ⟨A, mem_filter.mpr ⟨aU, rfl⟩⟩
  obtain ⟨bU, eq⟩ := mem_filter.mp bM; have basis := (mem_filter.mp bU).2
  refine ⟨B, basis, ?_, fun D hd => eq.le.trans (amin _ (mem_filter.mpr ⟨mem_univ _, hd⟩))⟩
  intro b hb; by_contra bad
  obtain ⟨c, hc, fresh, le, new⟩ := improve sub rich B basis hb
  let D := insert c (B.erase b); have dU : D ∈ U := mem_filter.mpr ⟨mem_univ _, new⟩
  have costLe : costB D ≤ costB B := by
    change (∑ a ∈ insert c (B.erase b), weight w a) ≤ ∑ a ∈ B, weight w a
    rw [sum_insert fresh, ← sum_erase_add _ _ hb, add_comm]; exact add_le_add (le_refl _) le
  have dM : D ∈ M := mem_filter.mpr ⟨dU, le_antisymm (costLe.trans_eq eq) (amin _ dU)⟩
  have del : misses D = (misses B).erase b := by ext x; simp [misses, D]; grind
  have fewer := bmin D dM; rw [del] at fewer
  exact (not_lt_of_ge fewer) (card_erase_lt_of_mem (mem_filter.mpr ⟨hb, bad⟩))

/-- **A globally minimum cycle basis from Horton candidates.** Among all binary cycle bases
there is one of minimum total support weight consisting entirely of fundamental cycles of
the supplied shortest-path trees. The trees may have arbitrary ties and zero-weight edges.
The competitors range over all bases, not merely the bases of individual trees.

Source: J. D. Horton (1987), as presented by Kavitha et al., [§5.1, Definition 5.1 and
Lemma 5.2, pp. 219–220](https://page.math.tu-berlin.de/~moehring/adm3/adm3-2015/paperKreisbasen.pdf#page=21).
They allow independent choices of shortest-path trees. Their candidate set excludes shared
initial edges; the family here also includes cycles obtained by canceling a shared stem. -/
public theorem minimum [Fintype V] {w} (P : Trees G w) : ∃ B : Finset (Sym2 V → ZMod 2),
    IsCycleBasis G B ∧ (B : Set (Sym2 V → ZMod 2)) ⊆ candidates P ∧
      ∀ D, IsCycleBasis G D → ∑ c ∈ B, weight w c ≤ ∑ c ∈ D, weight w c :=
  min_family (candidates_le P) (fun _ h => at_level P _ h le_rfl)

private lemma bypass_cost (w : Sym2 V → ℝ≥0) {a b} (p : G.Walk a b) : cost w p.bypass ≤ cost w p :=
  (p.edges_bypass_sublist_edges.map w).sum_le_sum (fun _ _ => bot_le)
omit [DecidableEq V] in
private lemma best_path [Finite V] (w : Sym2 V → ℝ≥0) (conn : G.Connected) (x r : V) :
    ∃ p : G.Path x r, (∀ q : G.Walk x r, cost w p.val ≤ cost w q) ∧
      ∀ q : G.Walk x r, cost w q = cost w p.val → p.val.length ≤ q.length := by
  classical
  let _ := Fintype.ofFinite V
  let U := (univ : Finset (G.Path x r))
  have non : U.Nonempty := ⟨(conn x r).some.toPath, mem_univ _⟩
  obtain ⟨a, _, small⟩ := U.exists_min_image (fun p => cost w p.val) non
  let M := U.filter fun p => cost w p.val = cost w a.val
  obtain ⟨p, hp, short⟩ := M.exists_min_image (fun p => p.val.length)
    ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have eq := (mem_filter.mp hp).2; refine ⟨p, ?_, ?_⟩
  · intro q; rw [eq]; exact (small q.toPath (mem_univ _)).trans (bypass_cost w q)
  · intro q tie; have b : cost w q.toPath.val = cost w a.val :=
      le_antisymm ((bypass_cost w q).trans_eq (tie.trans eq)) (small _ (mem_univ _))
    exact (short q.toPath (mem_filter.mpr ⟨mem_univ _, b⟩)).trans q.length_bypass_le_length

omit [DecidableEq V] in
private lemma make_tree [Finite V] (w : Sym2 V → ℝ≥0) (conn : G.Connected) (r : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x (p : T.Walk r x), p.IsPath →
      ∀ q : G.Walk r x, cost w p ≤ cost w q := by
  classical
  let _ := Fintype.ofFinite V
  choose p best short using fun x => best_path w conn x r
  let d (x : V) := cost w (p x).val; let n (x : V) := (p x).val.length
  have dr : d r = 0 := le_antisymm (best r .nil) bot_le
  have step (x : V) (ne : x ≠ r) : ∃ y, G.Adj x y ∧ w s(x, y) + d y = d x ∧ n y < n x := by
    let q := (p x).val; have qne : ¬q.Nil := Walk.not_nil_of_ne ne
    let y := q.snd; have xy : G.Adj x y := q.adj_snd qne
    have decomp := q.cons_tail_eq qne
    have val : d x = w s(x, y) + cost w q.tail := by
      change cost w q = _; exact (congrArg (cost w) decomp).symm
    have len : n x = q.tail.length + 1 := by
      change q.length = _; exact (q.length_tail_add_one qne).symm
    have low := best y q.tail; have high := best x (.cons xy (p y).val)
    change d x ≤ w s(x, y) + d y at high
    have eq : w s(x, y) + d y = d x := le_antisymm (val ▸ add_le_add (le_refl _) low) high
    have eqcost : cost w q.tail = d y := by rw [val] at eq; exact (add_left_cancel eq).symm
    have tailShort := short y q.tail eqcost
    refine ⟨y, xy, eq, ?_⟩; change n y ≤ q.tail.length at tailShort; omega
  let par (x : V) := if h : x = r then r else (step x h).choose
  have pred (x) (h : x ≠ r) : G.Adj x (par x) ∧ w s(x, par x) + d (par x) = d x ∧
      n (par x) < n x := by
    simpa [par, h] using (step x h).choose_spec
  let es := (univ.erase r).image fun x => s(x, par x)
  let T := fromEdgeSet (es : Set (Sym2 V))
  have sub : T ≤ G := by
    intro x y xy; obtain ⟨a, ha, eq⟩ := mem_image.mp xy.1; have v := (pred a (mem_erase.mp ha).1).1
    exact G.mem_edgeSet.mp (eq ▸ (show s(a, par a) ∈ G.edgeSet from v))
  have route (x : V) : ∃ q : T.Walk x r, cost w q = d x := by
    generalize k : n x = a; induction a using Nat.strong_induction_on generalizing x with
    | ind a ih =>
      by_cases same : x = r
      · subst x; exact ⟨.nil, dr.symm⟩
      · obtain ⟨adj, eq, sm⟩ := pred x same; obtain ⟨q, hq⟩ := ih _ (k ▸ sm) (par x) rfl
        have actual : T.Adj x (par x) :=
          ⟨mem_image.mpr ⟨x, mem_erase.mpr ⟨same, mem_univ _⟩, rfl⟩, adj.ne⟩
        exact ⟨.cons actual q, by simpa [cost, hq, ← eq] using (congrArg (w s(x, par x)+·) hq)⟩
  have : Nonempty V := ⟨r⟩
  have tc : T.Connected :=
    ⟨fun a b => (route a).choose.reachable.trans (route b).choose.reachable.symm⟩
  have edgeSub : T.edgeFinset ⊆ es := fun e he => by
    have inG := T.mem_edgeFinset.mp he
    rw [show T = fromEdgeSet es from rfl, edgeSet_fromEdgeSet] at inG; exact inG.1
  have bound := (card_le_card edgeSub).trans card_image_le
  rw [card_erase_of_mem (mem_univ r), card_univ, edgeFinset_card] at bound
  have lower := tc.card_vert_le_card_edgeSet_add_one; simp only [Nat.card_eq_fintype_card] at lower
  have tree : T.IsTree := isTree_iff_connected_and_card.mpr ⟨tc, by
    simp only [Nat.card_eq_fintype_card]
    have nz : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩; omega⟩
  refine ⟨T, sub, tree, ?_⟩; intro x path ok q
  obtain ⟨walk, wc⟩ := route x
  have same : path.reverse = walk.bypass :=
    (tree.existsUnique_path _ _).unique ok.reverse walk.bypass_isPath
  calc cost w path = cost w path.reverse := by simp [cost, List.map_reverse]
       _ = cost w walk.bypass := congrArg _ same
       _ ≤ cost w walk := bypass_cost w walk
       _ = d x := wc
       _ ≤ cost w q.reverse := best x q.reverse
       _ = cost w q := by simp [cost, List.map_reverse]

omit [DecidableEq V] in
/-- **Existence of shortest-path-tree input with ties.** Every finite connected simple graph
with nonnegative real edge weights admits the required rooted trees. Minimize cost, then
number of edges, so chosen predecessor steps strictly decrease the second quantity even
when some edges have weight zero.

Source: Borradaile et al., [§5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9), using one shortest-path tree per root. The tie handling is explicit here. -/
public theorem trees_exist [Finite V] (w : Sym2 V → ℝ≥0) (conn : G.Connected) :
    Nonempty (Trees G w) := by
  classical choose T sub tree opt using make_tree w conn
  exact ⟨⟨T, sub, tree, opt⟩⟩

private noncomputable def edgeChord {w} (P : Trees G w) (r : V) : Sym2 V → Vec V :=
  Sym2.lift ⟨chord P r, chord_swap P r⟩

/-- **Size of the Horton pool.** Each tree supplies one vector per non-tree edge before
deduplication. Thus there are at most $n(m-(n-1))$ distinct candidates for a connected
$n$-vertex graph with $m$ edges. Duplicates across roots cost no extra basis entries.

Source: Borradaile et al., [§5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9). -/
public theorem pool_bound [Fintype V] {w} (P : Trees G w) :
    (candidates P).ncard ≤ Fintype.card V * (G.edgeSet.ncard - (Fintype.card V - 1)) := by
  classical
  let A r := (G.edgeFinset \ (P.tree r).edgeFinset).image (edgeChord P r)
  have pool : candidates P = (↑(univ.biUnion A) : Set (Vec V)) := by
    ext v; constructor
    · rintro ⟨r, x, y, xy, no, rfl⟩
      exact mem_biUnion.mpr ⟨r, mem_univ _,
        mem_image.mpr ⟨s(x, y), mem_sdiff.mpr ⟨by simpa using xy, by simpa using no⟩, rfl⟩⟩
    · intro m; obtain ⟨r, _, m⟩ := mem_biUnion.mp m; obtain ⟨e, he, rfl⟩ := mem_image.mp m
      induction e with | h x y =>
        obtain ⟨h1, h2⟩ := mem_sdiff.mp he
        exact ⟨r, x, y, by simpa using h1, by simpa using h2, rfl⟩
  rw [pool, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
  change _ ≤ Fintype.card V * (G.edgeFinset.card - _)
  refine card_biUnion_le.trans ?_
  calc ∑ r, (A r).card ≤ ∑ _r : V, (G.edgeFinset.card - (Fintype.card V - 1)) := by
         apply sum_le_sum; intro r _; apply card_image_le.trans
         rw [card_sdiff_of_subset (by simpa using P.sub r)]
         have k := (P.isTree r).card_edgeFinset; omega
       _ = _ := by simp

private abbrev binarySpan [Fintype V] (l : List (Vec V)) : Finset (Vec V) :=
  l.foldr (fun a s => s ∪ s.image (a+·)) {0}
omit [DecidableEq V] in
private lemma binary_spec [Fintype V] (l : List (Vec V)) (v : Vec V) :
    v ∈ binarySpan l ↔ v ∈ span (ZMod 2) {a | a ∈ l} := by
  induction l generalizing v with
  | nil => simp [binarySpan]
  | cons a l ih =>
    rw [show {b | b ∈ a :: l} = insert a {b | b ∈ l} by ext; simp]; rw [mem_span_insert]
    rw [show binarySpan (a :: l) = binarySpan l ∪ (binarySpan l).image (a+·) from rfl]
    simp only [mem_union, mem_image, ih]; constructor
    · rintro (hv | ⟨z, hz, rfl⟩)
      · exact ⟨0, v, hv, by simp⟩
      · exact ⟨1, z, hz, by simp⟩
    · rintro ⟨k, z, hz, rfl⟩; have alt : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
      rcases alt k with rfl | rfl <;> simp_all

/-- **Greedy independence scan on a candidate list.** Scan the input from right to left,
keeping a vector precisely when it is not in the binary span already kept. Supply the list
in nonincreasing weight order to scan cheapest first. Equal weights and duplicates are fine.
The finite span table here is for kernel-checkable small cases, not a fast elimination routine.

Source: Kavitha et al., [§5.1, Theorem 5.1, pp. 218–219](https://page.math.tu-berlin.de/~moehring/adm3/adm3-2015/paperKreisbasen.pdf#page=21),
for greedy independence of cycle vectors over the binary field. -/
@[expose] public def select [Fintype V] : List (Sym2 V → ZMod 2) → List (Sym2 V → ZMod 2)
  | [] => []
  | a :: l =>
    let B := select l
    let S := B.foldr (fun b (s : Finset (Sym2 V → ZMod 2)) => s ∪ s.image (b+·)) {0}
    if a ∈ S then B else a :: B
omit [DecidableEq V] in
private lemma select_cons [Fintype V] (a : Vec V) (l : List (Vec V)) :
    select (a :: l) = if a ∈ binarySpan (select l) then select l else a :: select l := rfl
private abbrev keep [Fintype V] (l : List (Vec V)) : Set (Vec V) := {v | v ∈ select l}
omit [DecidableEq V] in
private lemma scan [Fintype V] (l : List (Vec V)) :
    (keep l ⊆ {v | v ∈ l}) ∧ LinearIndepOn (ZMod 2) id (keep l) ∧
    span (ZMod 2) (keep l) = span (ZMod 2) {v | v ∈ l} := by
  classical
  induction l with
  | nil => simp [keep, select]
  | cons a l ih =>
    have all : {b | b ∈ a :: l} = insert a {b | b ∈ l} := by ext; simp
    rw [all]; by_cases old : a ∈ binarySpan (select l)
    · have eq : keep (a :: l) = keep l := by simp [keep, select_cons, old]
      rw [eq, span_insert_eq_span (ih.2.2 ▸ (binary_spec _ _).mp old)]
      exact ⟨ih.1.trans (Set.subset_insert ..), ih.2⟩
    · have neq := (binary_spec _ _).not.mp old
      have eq : keep (a :: l) = insert a (keep l) := by ext; simp [keep, select_cons, old]
      rw [eq, linearIndepOn_id_insert (fun ha => neq (subset_span ha))]
      exact ⟨Set.insert_subset_insert ih.1, ⟨ih.2.1, neq⟩, by rw [span_insert, span_insert, ih.2.2]⟩
omit [DecidableEq V] in
private lemma scan_cost [Fintype V] (w : Sym2 V → ℝ≥0) (l : List (Vec V))
    (order : l.Pairwise (fun x y => weight w y ≤ weight w x)) :
    ∀ v ∈ l, v ∈ span (ZMod 2) {b | b ∈ keep l ∧ weight w b ≤ weight w v} := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨first, ord⟩ := List.pairwise_cons.mp order
    have inc : keep l ⊆ keep (a :: l) := by
      intro b hb; change b ∈ select (a :: l)
      by_cases h : a ∈ binarySpan (select l) <;> simp [select_cons, h, show b ∈ select l from hb]
    intro v hv; rcases List.mem_cons.mp hv with eq | hv
    · subst v; by_cases old : a ∈ binarySpan (select l)
      · apply span_mono (s := keep l) _ ((binary_spec _ _).mp old)
        exact fun b hb => ⟨inc hb, first b ((scan l).1 hb)⟩
      · apply subset_span; exact ⟨by simp [keep, select_cons, old], le_rfl⟩
    · apply span_mono _ (ih ord v hv); exact fun b hb => ⟨inc hb.1, hb.2⟩

/-- **Correctness of cheapest-first Horton selection.** If a list enumerates precisely the
Horton candidates, sorted with the lightest at the right, the independent vectors retained
by the scan form a globally minimum-weight basis. Comparison is with every basis of the
whole cycle space. Different orders within a tie need not yield the same basis.

Source: Kavitha et al., [§5.1, Theorem 5.1 and Lemma 5.2, p. 219](https://page.math.tu-berlin.de/~moehring/adm3/adm3-2015/paperKreisbasen.pdf#page=21),
for cheapest-first selection and a Horton family containing a minimum basis. -/
public theorem greedy [Fintype V] {w} (P : Trees G w) (l : List (Sym2 V → ZMod 2))
    (pool : ∀ v, v ∈ l ↔ v ∈ candidates P)
    (order : l.Pairwise (fun x y => weight w y ≤ weight w x)) :
    IsCycleBasis G (select l).toFinset ∧ ∀ D, IsCycleBasis G D →
      ∑ c ∈ (select l).toFinset, weight w c ≤ ∑ c ∈ D, weight w c := by
  classical
  let B := (select l).toFinset
  have sub : keep l ⊆ space G := fun b hb => candidates_le P ((pool b).mp ((scan l).1 hb))
  have rich (b) (hb : b ∈ space G) :
      b ∈ span (ZMod 2) {v | v ∈ keep l ∧ weight w v ≤ weight w b} := by
    refine (span_le.mpr ?_) (at_level P _ hb le_rfl); intro v hv
    apply span_mono (s := {z | z ∈ keep l ∧ weight w z ≤ weight w v}) _
      (scan_cost w l order v ((pool _).mpr hv.1))
    exact fun z hz => ⟨hz.1, hz.2.trans hv.2⟩
  obtain ⟨D, base, inc, opt⟩ := min_family sub rich
  have eq : D = B := by
    ext b; constructor
    · intro h; exact List.mem_toFinset.mpr (inc h)
    · intro h; have hb : b ∈ keep l := List.mem_toFinset.mp h
      by_contra no; let S := keep l \ {b}
      have ne : b ∉ S := by simp [S]
      have ins : insert b S = keep l := by ext x; by_cases h : x = b <;> simp [S, h, hb]
      have lin := (scan l).2.1; rw [← ins, linearIndepOn_id_insert ne] at lin
      apply lin.2; apply span_mono (s := (D : Set (Vec V))) _ (base.2 ▸ sub hb)
      exact fun x hx => ⟨inc hx, fun e => no ((Set.mem_singleton_iff.mp e) ▸ hx)⟩
  subst D; exact ⟨base, opt⟩

/-- **Candidate enumeration from root-path bit vectors.** Given one root-to-vertex vector
per ordered pair, add the two endpoint vectors and the edge indicator. Omit zero vectors
and discard repetitions. A caller with precomputed shortest-path trees need not enumerate
all simple cycles to produce this input to the independence scan.

Source: Borradaile et al., [§5, pp. 8–10](https://arxiv.org/pdf/1607.05112v1#page=9), for root-path signatures and fundamental cycles. -/
@[expose] public def tablePool [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : V → V → Sym2 V → ZMod 2) : Finset (Sym2 V → ZMod 2) :=
  (((univ : Finset (V × V × V)).filter (fun t => G.Adj t.2.1 t.2.2)).image (fun (r, x, y) =>
    R r x + (fun e => if e = s(x, y) then 1 else 0) + R r y)).erase 0

/-- **Correctness of the root-path table.** If the supplied rows are the path vectors of
the shortest-path trees, the finite pool equals exactly the mathematical Horton family.
Zero-weight edges are not removed; only the zero *vector* is.

Source: Borradaile et al., [§5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=9). -/
public theorem table_spec [Fintype V] [DecidableRel G.Adj] {w} (P : Trees G w)
    (R : V → V → Sym2 V → ZMod 2)
    (ok : ∀ r x (p : (P.tree r).Walk r x), p.IsPath → R r x = vector p) :
    ∀ v, v ∈ tablePool G R ↔ v ∈ candidates P := by
  classical
  have eq (r x) := ok r x _ (path_ok (P.isTree r) r x)
  intro v; simp only [tablePool, mem_erase, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨ne, r, x, y, xy, rfl⟩
    have id : R r x + (fun e => if e = s(x, y) then 1 else 0) + R r y = chord P r x y := by
      rw [eq, eq]; rfl
    exact ⟨r, x, y, xy, fun edge => ne (id.trans (tree_zero P r edge)), id.symm⟩
  · rintro ⟨r, x, y, xy, out, rfl⟩; obtain ⟨q, cyc, ve⟩ := simple_chord P r xy out
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil q.edges (by simpa using cyc.not_nil)
    refine ⟨?_, r, x, y, xy, ?_⟩
    · intro zero; have bit := congrFun (ve.trans zero) e; change listVec q.edges e = 0 at bit
      simp [val_nodup _ cyc.isTrail.edges_nodup, he] at bit
    · rw [eq, eq]; rfl

/-- **A finite minimum-basis certificate for integer lengths.** Check candidate coverage,
check the right-to-left cost order, and read off the cost of the retained independent rows.
The resulting natural number is a lower bound on every real total basis weight and is
attained by the returned basis. Integer costs here are a specialization, not a hypothesis
of Horton's theorem.

Source: Borradaile et al., [§1.1, p. 1 and §5, pp. 8–9](https://arxiv.org/pdf/1607.05112v1#page=2), for the greedy minimum-weight cycle basis. -/
public theorem certificate [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → ℕ)
    (P : Trees G (fun e => (w e : ℝ≥0)))
    (R : V → V → Sym2 V → ZMod 2)
    (ok : ∀ r x (p : (P.tree r).Walk r x), p.IsPath → R r x = vector p)
    (l : List (Sym2 V → ZMod 2)) (cover : l.toFinset = tablePool G R)
    (order : l.Pairwise (fun a b => (∑ e, if b e = 0 then 0 else w e) ≤
      ∑ e, if a e = 0 then 0 else w e)) :
    let W := fun e => (w e : ℝ≥0)
    IsCycleBasis G (select l).toFinset ∧
      IsLeast {z | ∃ B, IsCycleBasis G B ∧ ∑ c ∈ B, weight W c = z}
      ((∑ c ∈ (select l).toFinset, ∑ e, if c e = 0 then 0 else w e : ℕ) : ℝ≥0) := by
  classical
  let W := fun e => (w e : ℝ≥0); let n (v : Vec V) : ℕ := ∑ e, if v e = 0 then 0 else w e
  have cast (v) : (n v : ℝ≥0) = weight W v := by simp [n, weight, W, Nat.cast_ite]
  have ⟨base, minim⟩ := greedy P l
    (fun v => by rw [← List.mem_toFinset, cover, table_spec P R ok])
    (order.imp (by intro a b h; rw [← cast, ← cast]; exact_mod_cast h))
  have total : ((∑ c ∈ (select l).toFinset, n c : ℕ) : ℝ≥0) =
      ∑ c ∈ (select l).toFinset, weight W c := by
    simp [cast]
  change IsCycleBasis G _ ∧ IsLeast _ ((∑ c ∈ (select l).toFinset, n c : ℕ) : ℝ≥0); rw [total]
  exact ⟨base, ⟨_, base, rfl⟩, fun _ ⟨B, h, eq⟩ => eq ▸ minim B h⟩

end SimpleGraph.Horton
