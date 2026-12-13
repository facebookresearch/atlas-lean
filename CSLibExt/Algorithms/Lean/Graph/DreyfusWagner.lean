/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DreyfusWagner.Table
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.Dijkstra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Algebra.Order.Monoid.WithTop
import Batteries.Data.Vector.Lemmas
import Mathlib.Tactic.Tauto

/-!
# Dreyfus–Wagner on the original graph

Compare the subset table with every feasible edge network, expand the chosen shortest
links, and delete redundant edges. The finite natural-weight solver computes the link
lengths and paths internally and returns the original edges of a minimum Steiner tree.

Source: Hougardy, Silvanus and Vygen, [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3),
distinguish the classical Dreyfus–Wagner subset order from their goal-directed algorithm.
They contract zero-cost edges for their presentation; here zero-cost edges are kept.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.DreyfusWagner

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {W : Type*} [AddCommMonoid W] [LinearOrder W]
  [IsOrderedAddMonoid W]

/-- **Feasible Steiner edges in the original graph.** Every required terminal must be
reachable from the root using only the selected original edges. Competitors may include
cycles, repeated use of vertices in paths, and extra Steiner vertices; the objective
charges an undirected edge just once.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for Steiner trees
in an edge-weighted undirected graph. Nonnegative costs allow cycles to be pruned. -/
def Connects (G : SimpleGraph V) (r : V) (S : Finset V) (E : Finset (Sym2 V)) : Prop :=
  (E : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ t ∈ S, (fromEdgeSet (E : Set (Sym2 V))).Reachable r t

omit [LinearOrder W] [IsOrderedAddMonoid W] in
private lemma graft (d : V → V → W) (zero : ∀ x, d x x = 0) (r x y : V) (p : Plan V)
    (hx : x ∈ p.leaves) : ∃ q : Plan V, q.leaves = insert y p.leaves ∧
      q.cost d r = p.cost d r + d x y := by
  induction p generalizing r with
  | empty => simp [Plan.leaves] at hx
  | tip z =>
    obtain rfl : x = z := mem_singleton.mp hx
    exact ⟨.fork x (.tip x) (.tip y),by ext; simp [Plan.leaves,or_comm],by simp [Plan.cost,zero]⟩
  | fork u p q ih iq =>
    rcases mem_union.mp hx with hp | hq
    · obtain ⟨z,hz,eq⟩ := ih u hp
      exact ⟨.fork u z q,by simp [Plan.leaves,hz],by simp only [Plan.cost,eq]; ac_rfl⟩
    · obtain ⟨z,hz,eq⟩ := iq u hq
      exact ⟨.fork u p z,by ext; simp [Plan.leaves,hz],by simp only [Plan.cost,eq]; ac_rfl⟩

omit [DecidableEq V] in
private lemma crosses {G : SimpleGraph V} (L : Finset V) {r t : V} (p : G.Walk r t)
    (hr : r ∈ L) (ht : t ∉ L) : ∃ x ∈ L, ∃ y ∉ L, G.Adj x y := by
  induction p with
  | nil => exact (ht hr).elim
  | @cons r v t adj tail ih => by_cases hv : v ∈ L
                               · exact ih hv ht
                               · exact ⟨r,hr,v,hv,adj⟩

omit [DecidableEq V] in
private lemma keep_inside {F : Finset (Sym2 V)} {L : Finset V}
    (internal : ∀ e ∈ F, ∀ x ∈ e, x ∈ L) {x y : V}
    (p : (fromEdgeSet (F : Set (Sym2 V))).Walk x y) (hx : x ∈ L) : y ∈ L := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (internal _ ((fromEdgeSet_adj _).mp h).1 _ (Sym2.mem_mk_right ..))

private lemma insert_graph (F : Finset (Sym2 V)) (x y : V) :
    fromEdgeSet (↑(insert s(x, y) F) : Set (Sym2 V)) = fromEdgeSet ↑F ⊔ edge x y := by
  ext a b; simp only [fromEdgeSet_adj,mem_coe,mem_insert,sup_adj,edge_adj,Sym2.eq_iff]; tauto

-- Grow a tree outward from the root inside an arbitrary feasible edge set. Every
-- added edge is new and joins a previously reached vertex to one outside the tree.
-- A graft preserves an available tip at each visited vertex, including internal ones.
private lemma grow (G : SimpleGraph V) (w : Sym2 V → W) (d : V → V → W) (self : ∀ x, d x x = 0)
    (edgeLe : ∀ u v, G.Adj u v → d u v ≤ w s(u, v)) (r : V) (S : Finset V) (C : Finset (Sym2 V))
    (feas : Connects G r S C) : ∃ F ⊆ C, ∃ p : Plan V, S ⊆ p.leaves ∧
      p.cost d r ≤ ∑ e ∈ F, w e ∧ Connects G r S F ∧ (fromEdgeSet (↑F : Set (Sym2 V))).IsAcyclic ∧
      ∀ e ∈ F, ∀ x ∈ e, (fromEdgeSet (↑F : Set (Sym2 V))).Reachable r x := by
  have loop (n : ℕ) (F : Finset (Sym2 V)) (sub : F ⊆ C) (fuel : C.card - F.card ≤ n) (p : Plan V)
      (root : r ∈ p.leaves) (cost : p.cost d r ≤ ∑ e ∈ F, w e)
      (acyc : (fromEdgeSet (↑F : Set (Sym2 V))).IsAcyclic)
      (reach : ∀ x ∈ p.leaves, (fromEdgeSet (↑F : Set (Sym2 V))).Reachable r x)
      (inside : ∀ e ∈ F, ∀ x ∈ e, x ∈ p.leaves) : ∃ F' ⊆ C, ∃ q : Plan V, S ⊆ q.leaves ∧
        q.cost d r ≤ ∑ e ∈ F', w e ∧ Connects G r S F' ∧
        (fromEdgeSet (↑F' : Set (Sym2 V))).IsAcyclic ∧
        ∀ e ∈ F', ∀ x ∈ e, (fromEdgeSet (↑F' : Set (Sym2 V))).Reachable r x := by
    induction n generalizing F p with
    | zero =>
      have sEq : F = C := eq_of_subset_of_card_le sub (by omega)
      subst C; have ok : S ⊆ p.leaves := fun t ht => keep_inside inside (feas.2 t ht).some root
      exact ⟨F,Subset.rfl,p,ok,cost,feas,acyc,fun e he x hx => reach x (inside e he x hx)⟩
    | succ n ih =>
      by_cases done : S ⊆ p.leaves
      · exact ⟨F,sub,p,done,cost,⟨fun _ h => feas.1 (sub h),fun t ht => reach _ (done ht)⟩,acyc,
          fun e he x hx => reach _ (inside e he x hx)⟩
      obtain ⟨t,ht,miss⟩ := Finset.not_subset.mp done
      obtain ⟨x,hx,y,hy,adj⟩ := crosses p.leaves (feas.2 t ht).some root miss
      have inC := (fromEdgeSet_adj _).mp adj |>.1
      have out : s(x, y) ∉ F := fun h => hy (inside _ h _ (Sym2.mem_mk_right ..))
      have sub' : insert s(x, y) F ⊆ C := insert_subset inC sub
      have notR : ¬ (fromEdgeSet (↑F : Set (Sym2 V))).Reachable x y := fun h =>
        hy (keep_inside inside h.some hx)
      obtain ⟨q,newLeaves,newCost⟩ := graft d self r x y p hx
      have mono : fromEdgeSet (↑F : Set (Sym2 V)) ≤
          fromEdgeSet (↑(insert s(x, y) F) : Set (Sym2 V)) :=
        fromEdgeSet_mono (fun _ he => mem_insert_of_mem he)
      have xy : (fromEdgeSet (↑(insert s(x, y) F) : Set (Sym2 V))).Adj x y :=
        (fromEdgeSet_adj _).mpr ⟨mem_insert_self ..,adj.ne⟩
      have left : C.card - (insert s(x, y) F).card ≤ n := by
        have := card_le_card sub'; rw [card_insert_of_notMem out] at *; omega
      apply ih (insert s(x, y) F) sub' left q
      · rw [newLeaves]; exact mem_insert_of_mem root
      · rw [newCost,sum_insert out,add_comm]; exact add_le_add (edgeLe x y (feas.1 inC)) cost
      · rw [insert_graph]; exact acyc.sup_edge_of_not_reachable notR
      · intro z hz; rw [newLeaves] at hz; rcases mem_insert.mp hz with rfl | old
        · exact ((reach x hx).mono mono).trans xy.reachable
        · exact (reach _ old).mono mono
      · intro e he z hz; rw [newLeaves]; rcases mem_insert.mp he with rfl | old
        · rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact mem_insert_of_mem hx
          · exact mem_insert_self ..
        · exact mem_insert_of_mem (inside e old z hz)
  apply loop C.card ∅ (empty_subset _) (by simp) (.tip r) (mem_singleton_self _)
    (by simp [Plan.cost,self])
  · simp
  · intro x hx; obtain rfl := mem_singleton.mp hx; exact Reachable.rfl
  · simp

/-- **Every feasible original-edge network bounds the dynamic program.** Assume nonnegative
edge prices and link costs, zero diagonal, the triangle inequality, and link costs no
greater than the price of each original edge. If all ambient vertices are supplied as
sites, the rooted DP value is at most the sum of the edge prices of any network connecting
the root to every requested terminal; a competing network need not be a tree.

Source: Hougardy et al., [§2, pp. 3–6](https://arxiv.org/pdf/1406.0492v3#page=3), for exact rooted
Steiner labels; the growing-tree comparison is proved here. -/
theorem solve_le_network (G : SimpleGraph V) (w : Sym2 V → W) (nnw : ∀ e, 0 ≤ w e)
    (d : V → V → W) (nn : ∀ x y, 0 ≤ d x y) (self : ∀ x, d x x = 0)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (edgeLe : ∀ u v, G.Adj u v → d u v ≤ w s(u, v))
    (sites ts : List V) (all : ∀ v, v ∈ sites) (r : V) {E : Finset (Sym2 V)}
    (ok : Connects G r ts.toFinset E) :
    (solve d sites ts r).1 ≤ ∑ e ∈ E, w e := by
  obtain ⟨F,sub,p,cover,cost,_⟩ := grow G w d self edgeLe r ts.toFinset E ok
  exact ((solve_plan d nn tri sites ts all r).2.2 p cover).trans (cost.trans
    (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => nnw e)))

/-- **Expansion of shortest-path links to original edges.** Supply a path edge set
for each link, and union the selected links throughout the plan. Overlapping original
edges appear once, even when two subplans use the same path.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for reconstruction from
root shifts and merges. The edge-set expansion is verified here. -/
def Plan.expand (path : V → V → Finset (Sym2 V)) (r : V) : Plan V → Finset (Sym2 V)
  | .empty => ∅
  | .tip t => path r t
  | .fork u p q => path r u ∪ (p.expand path u ∪ q.expand path u)

/-- **Routable branches.** Every link actually requested by the plan has a path in the ambient
undirected graph. Unused vertices need not be connected, nor need unrelated pairs be reachable.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for expansion in the
original network. This condition allows disconnected ambient graphs. -/
def Routable (G : SimpleGraph V) (r : V) : Plan V → Prop
  | .empty => True
  | .tip t => G.Reachable r t
  | .fork u p q => G.Reachable r u ∧ Routable G u p ∧ Routable G u q

private lemma union_bound (w : Sym2 V → W) (nnw : ∀ e, 0 ≤ w e) (A B : Finset (Sym2 V)) :
    (∑ e ∈ A ∪ B, w e) ≤ (∑ e ∈ A, w e) + ∑ e ∈ B, w e := by
  rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun e _ => nnw e)

private lemma expand_ok (G : SimpleGraph V) (w : Sym2 V → W) (nnw : ∀ e, 0 ≤ w e)
    (d : V → V → W) (path : V → V → Finset (Sym2 V))
    (cert : ∀ x y, G.Reachable x y → Connects G x {y} (path x y) ∧ ∑ e ∈ path x y, w e ≤ d x y)
    (p : Plan V) (r : V) (ok : Routable G r p) :
    Connects G r p.leaves (p.expand path r) ∧ (∑ e ∈ p.expand path r, w e) ≤ p.cost d r := by
  induction p generalizing r with
  | empty => exact ⟨⟨by simp [Plan.expand],by simp [Plan.leaves]⟩,by simp [Plan.expand,Plan.cost]⟩
  | tip t => exact cert _ _ ok
  | fork u p q hp hq =>
    obtain ⟨link,cost⟩ := cert r u ok.1
    obtain ⟨one,lp⟩ := hp u ok.2.1; obtain ⟨two,lq⟩ := hq u ok.2.2
    let A := path r u; let B := p.expand path u; let C := q.expand path u
    have push {F : Finset (Sym2 V)} (sub : F ⊆ A ∪ (B ∪ C)) :
        fromEdgeSet (F : Set (Sym2 V)) ≤ fromEdgeSet (↑(A ∪ (B ∪ C)) : Set (Sym2 V)) :=
          fromEdgeSet_mono sub
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro e he; rcases mem_union.mp he with h | h
      · exact link.1 h
      · rcases mem_union.mp h with h | h
        · exact one.1 h
        · exact two.1 h
    · intro t ht; apply ((link.2 u (mem_singleton_self _)).mono (push subset_union_left)).trans
      rcases mem_union.mp ht with h | h
      · exact (one.2 t h).mono (push (subset_union_left.trans subset_union_right))
      · exact (two.2 t h).mono (push (subset_union_right.trans subset_union_right))
    · have children := (union_bound w nnw B C).trans (add_le_add lp lq)
      exact (union_bound w nnw A (B ∪ C)).trans (add_le_add cost children)

variable [Fintype V]

/-- **Trim redundant edges from an expanded Steiner plan.** Delete a scanned edge
whenever every requested terminal remains reachable from the root. Starting with a
feasible set and scanning all its edges leaves an inclusion-minimal feasible set, even
at zero price. This does not repair an infeasible input or test edges omitted from the scan.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for minimum Steiner trees
in the original graph. The zero-cost pruning step is verified here. -/
def trim (r : V) (S : Finset V) (E : Finset (Sym2 V)) : List (Sym2 V) → Finset (Sym2 V)
  | [] => E
  | e :: tail =>
    let H := fromEdgeSet (↑(E.erase e) : Set (Sym2 V))
    letI : DecidableRel H.Adj := fun _ _ => decidable_of_iff' _ (fromEdgeSet_adj _)
    if ∀ t ∈ S, H.Reachable r t then trim r S (E.erase e) tail else trim r S E tail

private lemma trim_ok (G : SimpleGraph V) (r : V) (S : Finset V) (es : List (Sym2 V))
    (E : Finset (Sym2 V)) (ok : Connects G r S E) :
    let F := trim r S E es
    F ⊆ E ∧ Connects G r S F ∧ ∀ e ∈ es, e ∈ F → ¬ Connects G r S (F.erase e) := by
  induction es generalizing E with
  | nil => exact ⟨Subset.rfl,ok,by simp⟩
  | cons e es ih =>
    simp only [trim]; split <;> rename_i tst
    · obtain ⟨sub,feas,no⟩ := ih (E.erase e) ⟨fun _ h => ok.1 (mem_of_mem_erase h),tst⟩
      refine ⟨sub.trans (erase_subset ..),feas,?_⟩
      intro f hf mem; rcases List.mem_cons.mp hf with rfl | h
      · exact (notMem_erase _ _ (sub mem)).elim
      · exact no _ h mem
    · obtain ⟨sub,feas,no⟩ := ih E ok
      refine ⟨sub,feas,?_⟩
      intro f hf mem; rcases List.mem_cons.mp hf with rfl | h
      · intro c; apply tst; intro t ht
        exact (c.2 t ht).mono (fromEdgeSet_mono (erase_subset_erase _ sub))
      · exact no _ h mem

/-- **Expand and prune a supplied plan.** Replace its links by the supplied edge sets,
then scan pairs of vertices from `sites` for edges that can be dropped while retaining
root-to-terminal reachability. This function does not check the paths, the optimality
of the plan, or whether `sites` covers the ambient graph; `recover_spec` gives the
guarantee for a routable optimal plan under those hypotheses.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for reconstructing the
Steiner tree from optimal labels. This implementation outputs undirected original edges. -/
def recover (path : V → V → Finset (Sym2 V)) (sites : List V) (S : Finset V) (r : V)
    (p : Plan V) : Finset (Sym2 V) :=
  trim r S (p.expand path r) ((sites.product sites).map fun xy => s(xy.1, xy.2))

/-- **Exact original-edge reconstruction.** Use all ambient sites, nonnegative edge prices
and nonnegative zero-diagonal link costs satisfying the triangle inequality and bounded
by the prices of adjacent edges. For each reachable pair, the supplied edges must connect
it at cost at most its link cost. If the minimizing plan is routable, its recovered edge
set connects the root to all demands, is acyclic and has no edge outside the root component.
Its cost equals the DP value and is least among all feasible original-edge networks.

Source: Hougardy et al., [§2, pp. 3–6](https://arxiv.org/pdf/1406.0492v3#page=3), for exact
Steiner labels. Duplicate edges and zero weights are handled explicitly here. -/
theorem recover_spec (G : SimpleGraph V) (w : Sym2 V → W) (nnw : ∀ e, 0 ≤ w e)
    (d : V → V → W) (nn : ∀ a b, 0 ≤ d a b) (self : ∀ a, d a a = 0)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (edgeLe : ∀ u v, G.Adj u v → d u v ≤ w s(u, v))
    (path : V → V → Finset (Sym2 V))
    (cert : ∀ a b, G.Reachable a b → Connects G a {b} (path a b) ∧ ∑ e ∈ path a b, w e ≤ d a b)
    (sites ts : List V) (all : ∀ v, v ∈ sites) (r : V)
    (usable : Routable G r (solve d sites ts r).2) :
    let z := solve d sites ts r
    let E := recover path sites ts.toFinset r z.2
    Connects G r ts.toFinset E ∧ (fromEdgeSet (↑E : Set (Sym2 V))).IsAcyclic ∧
      (∀ e ∈ E, ∀ x ∈ e, (fromEdgeSet (↑E : Set (Sym2 V))).Reachable r x) ∧
      (∑ e ∈ E, w e) = z.1 ∧
      IsLeast {v | ∃ F, Connects G r ts.toFinset F ∧ ∑ e ∈ F, w e = v} z.1 := by
  let z := solve d sites ts r
  obtain ⟨leaf,price,optimal⟩ := solve_plan d nn tri sites ts all r
  obtain ⟨feas,ub⟩ := expand_ok G w nnw d path cert z.2 r usable
  rw [show z.2.leaves = ts.toFinset from leaf] at feas
  let scan := (sites.product sites).map (fun xy => s(xy.1, xy.2))
  let E := trim r ts.toFinset (z.2.expand path r) scan
  obtain ⟨sub,ok,minimal⟩ := trim_ok G r ts.toFinset scan _ feas
  obtain ⟨F,subF,_,_,_,feasF,tree,inside⟩ := grow G w d self edgeLe r ts.toFinset E ok
  have eq : F = E := Subset.antisymm subF (by
    intro e he; by_contra no
    have tested : e ∈ scan := by
      obtain ⟨a,b⟩ := e; exact List.mem_map.mpr ⟨(a,b),List.mem_product.mpr ⟨all a,all b⟩,rfl⟩
    apply minimal _ tested he; refine ⟨fun _ h => ok.1 (mem_of_mem_erase h),fun t ht => ?_⟩
    exact (feasF.2 t ht).mono (fromEdgeSet_mono (subset_erase.mpr ⟨subF,no⟩)))
  have trimLe := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun e _ _ => nnw e)
  have upper := trimLe.trans (ub.trans_eq price.symm)
  have lower {A : Finset (Sym2 V)} (h : Connects G r ts.toFinset A) :=
    solve_le_network G w nnw d nn self tri edgeLe sites ts all r h
  have exactCost := le_antisymm upper (lower ok)
  rw [eq] at tree inside
  refine ⟨ok,tree,inside,exactCost,⟨E,ok,exactCost⟩,?_⟩
  rintro _ ⟨A,h,rfl⟩; exact lower h

section GraphSolver

open Cslib.Algorithms.Lean.DirectedAdjacency
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → ℕ)

/-- **Ordered adjacency adapter for the shortest-path prepass.** Use both directions
of every undirected input edge and do not supply artificial links between components.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for shortest-path
extension of Steiner labels. The implementation reuses the existing dense Dijkstra routine. -/
def adjacencyLists : DirectedAdjacency (Fin n) where
  vertices := List.finRange n
  vertices_nodup := List.nodup_finRange n
  vertices_complete := List.mem_finRange
  adjacency x := (List.finRange n).filter fun y => decide (G.Adj x y)

private lemma lists_edge {x y : Fin n} : (adjacencyLists G).Edge x y ↔ G.Adj x y := by
  simp [DirectedAdjacency.Edge,adjacencyLists]

/-- **All-pairs shortest-path witnesses.** Run the verified Dijkstra solver once from
each vertex of the finite undirected graph with natural edge costs. The vector stores
distance labels and predecessor pointers, not every expanded path. The subset updates read
the distances; reconstruction follows the pointers only for links used by the chosen plan.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for the shortest-path
part of the classical algorithm, not their goal-directed variant. -/
def paths : Vector (DijkstraResult n) n :=
  Vector.ofFn fun x => (dijkstra (adjacencyLists G) (fun a b => w s(a, b)) x).ret

/-- **Read an extended natural link length.** Read the destination label in the supplied
source row, mapping a missing label to infinity. For the Dijkstra cache of the input graph,
infinity means unreachable; a zero-cost connection between distinct vertices is finite.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for shortest-path costs.
This adapter includes disconnected inputs. -/
def linkLength (cache : Vector (DijkstraResult n) n) (x y : Fin n) : WithTop ℕ :=
  match (cache.get x).distance.get y with | none => ⊤ | some k => (k : WithTop ℕ)

/-- **Unordered pairs traversed by a vertex list.** Each pair of consecutive entries
contributes once to the resulting set, regardless of orientation or repetition. This
operation does not check graph adjacency or discard a consecutive pair of equal entries.
For a walk in the input graph, the resulting pairs are original edges.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for connecting paths
in a Steiner tree reconstruction. -/
def routeEdges : List (Fin n) → Finset (Sym2 (Fin n))
  | a :: b :: t => insert s(a, b) (routeEdges (b :: t))
  | _ => ∅

/-- **Read the edges of a predecessor path.** Reconstruct the destination path from
the supplied source row and take its unordered consecutive pairs. Missing paths give the
empty edge set; a one-vertex path also has no edges. For the verified cache of the graph,
a missing path means unreachable. An arbitrary cache is not validated by this reader.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for realizing root shifts
by paths in the input graph. -/
def linkEdges (cache : Vector (DijkstraResult n) n) (x y : Fin n) : Finset (Sym2 (Fin n)) :=
  routeEdges (((cache.get x).pathTo? y).getD [])

private abbrev D := linkLength (paths G w)
private abbrev wt (a b : Fin n) := w s(a, b)
private abbrev val (x y : Fin n) := (dijkstra (adjacencyLists G) (wt w) x).ret.distance.get y

private lemma read_length (x y : Fin n) : D G w x y =
    match val G w x y with | none => ⊤ | some k => (k : WithTop ℕ) := by
  simp [D,paths,linkLength,Vector.get_eq_getElem,val]

private lemma inf_iff (a b : Fin n) : D G w a b = ⊤ ↔ ¬ G.Reachable a b := by
  have h : (adjacencyLists G).Reachable a b ↔ G.Reachable a b := by
    rw [DirectedAdjacency.reachable_iff_reflTransGen,SimpleGraph.reachable_iff_reflTransGen]
    have eq : (adjacencyLists G).Edge = G.Adj :=
      funext fun _ => funext fun _ => propext (lists_edge G)
    rw [eq]
  rw [← h,← dijkstra_distance_eq_none_iff _ (wt w),read_length]
  change (match val G w a b with | none => ⊤ | some k => (k : WithTop ℕ)) = ⊤ ↔ val G w a b = none
  cases val G w a b <;> simp

private lemma path_upper {x y : Fin n} {k : ℕ} (p : HasPathWeight (adjacencyLists G) (wt w) x y k) :
    D G w x y ≤ k := by
  have ex := (reachable_iff_exists_hasPathWeight _ (wt w) x y).mpr ⟨k,p⟩
  rw [read_length]; cases found : val G w x y with
  | none => exact ((dijkstra_distance_eq_none_iff _ (wt w) x y).mp found ex).elim
  | some j => exact WithTop.coe_le_coe.mpr (dijkstra_distance_minimal _ _ _ _ _ _ found p)

private lemma path_cons (a : Fin n) {b c : Fin n} {l : List (Fin n)}
    (h : l.IsChainFromTo (adjacencyLists G).Edge b c) :
    pathWeight (wt w) (a :: l) = w s(a, b) + pathWeight (wt w) l := by
  cases l with
  | nil => exact (h.ne_nil rfl).elim
  | cons v l => obtain rfl : v = b := h.head_eq; rfl

private lemma dist_zero (r : Fin n) : D G w r r = 0 :=
  nonpos_iff_eq_zero.mp (path_upper G w (k := 0) ⟨[r],List.isChainFromTo_singleton,rfl⟩)

private lemma dist_step {a b : Fin n} (adj : G.Adj a b) (t : Fin n) :
    D G w a t ≤ (w s(a, b) : WithTop ℕ) + D G w b t := by
  rw [read_length G w b t]; cases found : val G w b t with
  | none => simp
  | some k =>
    obtain ⟨l,chain,eq⟩ := dijkstra_distance_realized _ _ _ _ _ found
    exact_mod_cast path_upper G w (k := w s(a, b) + k) ⟨a :: l,chain.cons ((lists_edge G).mpr adj),
      (path_cons G w a chain).trans (congrArg (_ + ·) eq)⟩

private lemma dist_triangle (a b c : Fin n) : D G w a c ≤ D G w a b + D G w b c := by
  rw [read_length G w a b]; cases found : val G w a b with
  | none => simp
  | some k =>
    obtain ⟨l,chain,eq⟩ := dijkstra_distance_realized _ _ _ _ _ found
    have bound {l : List (Fin n)} {x y : Fin n} (h : l.IsChainFromTo (adjacencyLists G).Edge x y) :
        D G w x c ≤ (pathWeight (wt w) l : WithTop ℕ) + D G w y c := by
      induction h using List.IsChainFromTo.head_induction_on with
      | h_refl => simp [pathWeight]
      | @h_head a b y l ab chain ih =>
        rw [path_cons G w a chain,Nat.cast_add,add_assoc]
        exact (dist_step G w ((lists_edge G).mp ab) c).trans (add_le_add_right ih _)
    simpa only [eq] using bound chain

private lemma routes_ok {a b : Fin n} (reach : G.Reachable a b) :
    Connects G a {b} (linkEdges (paths G w) a b) ∧
    (∑ e ∈ linkEdges (paths G w) a b, (w e : WithTop ℕ)) ≤ D G w a b := by
  have finite := not_iff_not.mpr (inf_iff G w a b) |>.mpr (not_not.mpr reach)
  let result := (dijkstra (adjacencyLists G) (wt w) a).ret
  cases found : result.pathTo? b with
  | none =>
    have none := (dijkstra_pathTo?_eq_none_iff _ (wt w) a b).mp found
    exact (finite (by rw [read_length]; simp only [val,none])).elim
  | some l =>
    obtain ⟨k,hk,head,last,chain,_,cost⟩ := dijkstra_pathTo?_spec _ (wt w) a b l found
    have h : l.IsChainFromTo (adjacencyLists G).Edge a b := by
      have non : l ≠ [] := by rintro rfl; contradiction
      exact ⟨chain,non,by simpa [List.head?_eq_some_head non] using head,
        by simpa [List.getLast?_eq_some_getLast non] using last⟩
    have certify {l : List (Fin n)} {x y : Fin n}
        (h : l.IsChainFromTo (adjacencyLists G).Edge x y) :
        Connects G x {y} (routeEdges l) ∧ (∑ e ∈ routeEdges l, w e) ≤ pathWeight (wt w) l := by
      induction h using List.IsChainFromTo.head_induction_on with
      | h_refl =>
        exact ⟨⟨by simp [routeEdges],fun t ht => (mem_singleton.mp ht) ▸ Reachable.rfl⟩,
          by simp [routeEdges,pathWeight]⟩
      | @h_head x b y l xb chain ih =>
        have adj := (lists_edge G).mp xb; rcases l with _|⟨v,l⟩
        · exact (chain.ne_nil rfl).elim
        obtain rfl : v = b := chain.head_eq
        let F := routeEdges (v :: l)
        have edge : (fromEdgeSet (↑(insert s(x, v) F) : Set (Sym2 (Fin n)))).Adj x v :=
          (fromEdgeSet_adj _).mpr ⟨mem_insert_self ..,adj.ne⟩
        have sub : fromEdgeSet (↑F : Set (Sym2 (Fin n))) ≤
            fromEdgeSet (↑(insert s(x, v) F) : Set (Sym2 (Fin n))) :=
          fromEdgeSet_mono (fun _ h => mem_insert_of_mem h)
        refine ⟨⟨?_,fun t ht => edge.reachable.trans ((ih.1.2 t ht).mono sub)⟩,?_⟩
        · intro e he; rcases mem_insert.mp he with rfl|old
          · exact adj
          · exact ih.1.1 old
        · change (∑ e ∈ insert s(x, v) F, w e) ≤ w s(x, v) + _
          by_cases mem : s(x, v) ∈ F
          · rw [insert_eq_of_mem mem]; exact ih.2.trans (Nat.le_add_left ..)
          · rw [sum_insert mem]; exact Nat.add_le_add_left ih.2 _
    obtain ⟨ok,le⟩ := certify h
    have links : linkEdges (paths G w) a b = routeEdges l := by
      have cache : (paths G w).get a = result := by simp [paths,result,Vector.get_eq_getElem]
      simp only [linkEdges,cache,found,Option.getD_some]
    rw [links,read_length]
    change _ ∧ _ ≤ (match result.distance.get b with | none => ⊤ | some k => (k : WithTop ℕ))
    rw [hk]; refine ⟨ok,?_⟩; change _ ≤ (k : WithTop ℕ); exact_mod_cast le.trans_eq cost

/-- **Exact Steiner tree on a finite graph with natural edge costs.** The root is a
required vertex. Precompute shortest paths from every vertex, run the subset DP, then
expand and prune its plan. Return `none` for unreachable demands, otherwise the exact
cost and original (unordered) tree edges. No complete-graph or connectivity assumption.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for shortest paths,
subset joins and optimal rooted labels. This version uses dense Dijkstra for the path prepass. -/
def graphSolve (ts : List (Fin n)) (r : Fin n) : Option (ℕ × Finset (Sym2 (Fin n))) :=
  let vs := List.finRange n
  let cache := paths G w
  let z := solve (linkLength cache) vs ts r
  (z.1 : Option ℕ).map fun cost => (cost,recover (linkEdges cache) vs ts.toFinset r z.2)

private lemma plan_finite (p : Plan (Fin n)) (r : Fin n) (fin : p.cost (D G w) r ≠ ⊤) :
    Routable G r p := by
  induction p generalizing r with
  | empty => trivial
  | tip t => exact not_not.mp (fun bad => fin ((inf_iff G w r t).mpr bad))
  | fork u p q hp hq =>
    change D G w r u + (p.cost (D G w) u + q.cost (D G w) u) ≠ ⊤ at fin
    refine ⟨not_not.mp (fun bad => fin (by rw [(inf_iff G w r u).mpr bad]; simp)),?_,?_⟩
    · apply hp; intro h; apply fin; rw [h]; simp
    · apply hq; intro h; apply fin; rw [h]; simp

/-- **Exactness, original tree edges and infeasibility of Dreyfus–Wagner.** On a
finite undirected graph with nonnegative integer edge costs, the solver either finds
a terminal unreachable from the root in the mathematical specification, or returns
an acyclic edge set in the root component with the stated minimum original-edge cost.
The minimum ranges over all feasible edge subsets, not only over enumerated plans or
terminal-only spanning trees. The empty extra demand set costs zero.

Source: Hougardy, Silvanus and Vygen, [§2, pp. 3–6](https://arxiv.org/pdf/1406.0492v3#page=3),
for exact Steiner subset labels. This proof includes disconnected inputs and zero-cost edges. -/
theorem graphSolve_spec (ts : List (Fin n)) (r : Fin n) :
    match graphSolve G w ts r with
    | none => ∃ t ∈ ts, ¬ G.Reachable r t
    | some (k,E) => Connects G r ts.toFinset E ∧ (fromEdgeSet (↑E : Set (Sym2 (Fin n)))).IsAcyclic ∧
        (∀ e ∈ E, ∀ x ∈ e, (fromEdgeSet (↑E : Set (Sym2 (Fin n)))).Reachable r x) ∧
        (∑ e ∈ E, w e) = k ∧
        IsLeast {v | ∃ F, Connects G r ts.toFinset F ∧ ∑ e ∈ F, w e = v} k := by
  let vs := List.finRange n
  let d := D G w
  let z := solve d vs ts r
  let wt' (e : Sym2 (Fin n)) : WithTop ℕ := w e
  have edge {u v} (h : G.Adj u v) : d u v ≤ wt' s(u, v) := by
    simpa only [dist_zero,add_zero] using dist_step G w h v
  have bound {F : Finset (Sym2 (Fin n))} (ok : Connects G r ts.toFinset F) : z.1 ≤ ∑ e ∈ F, wt' e :=
    solve_le_network G wt' (fun _ => zero_le) d (fun _ _ => zero_le) (dist_zero G w)
      (dist_triangle G w) (fun _ _ h => edge h) vs ts List.mem_finRange r ok
  have run : graphSolve G w ts r =
      Option.map (fun k => (k,recover (linkEdges (paths G w)) vs ts.toFinset r z.2))
      (z.1 : Option ℕ) := rfl
  rw [run]
  cases eq : (z.1 : Option ℕ) with
  | top =>
    change ∃ t ∈ ts, ¬ G.Reachable r t; by_contra! all
    have same : fromEdgeSet (↑G.edgeFinset : Set (Sym2 (Fin n))) = G := by simp
    have ok : Connects G r ts.toFinset G.edgeFinset := ⟨fun _ he => mem_edgeFinset.mp he,fun t ht =>
      by rw [same]; exact all t (List.mem_toFinset.mp ht)⟩
    have h := bound ok
    have inf : z.1 = ⊤ := eq
    rw [inf] at h
    have castEq : (∑ e ∈ G.edgeFinset, wt' e) = ((∑ e ∈ G.edgeFinset, w e : ℕ) : WithTop ℕ) := by
      simp [wt']
    rw [castEq] at h; exact WithTop.coe_ne_top (top_le_iff.mp h)
  | coe k =>
    have price : z.1 = (k : WithTop ℕ) := eq
    have finite : z.2.cost d r ≠ ⊤ := by
      rw [← (solve_plan d (fun _ _ => zero_le) (dist_triangle G w) vs ts List.mem_finRange r).2.1]
      exact price ▸ WithTop.coe_ne_top
    let E := recover (linkEdges (paths G w)) vs ts.toFinset r z.2
    obtain ⟨ok,tree,inside,cost,_⟩ := recover_spec G wt' (fun _ => zero_le) d (fun _ _ => zero_le)
      (dist_zero G w) (dist_triangle G w) (fun _ _ h => edge h) _ (fun _ _ => routes_ok G w)
      vs ts List.mem_finRange r (plan_finite G w z.2 r finite)
    have exactCost : ∑ e ∈ E, w e = k := by
      have h : (∑ e ∈ E, wt' e) = (k : WithTop ℕ) := cost.trans price
      dsimp [wt'] at h; exact_mod_cast h
    refine ⟨ok,tree,inside,exactCost,⟨E,ok,exactCost⟩,?_⟩
    rintro _ ⟨A,h,rfl⟩; have le := bound h; rw [price] at le; dsimp [wt'] at le; exact_mod_cast le

/-- **Failure precisely when a requested terminal is unreachable.** Disconnected
vertices outside the demand set do not cause failure. In particular, a root with no
additional demands is feasible even in a disconnected graph.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for root-and-subset
labels. This boundary condition is proved here for finite undirected graphs. -/
theorem graphSolve_eq_none_iff (ts : List (Fin n)) (r : Fin n) :
    graphSolve G w ts r = none ↔ ∃ t ∈ ts, ¬ G.Reachable r t := by
  have h := graphSolve_spec G w ts r
  cases eq : graphSolve G w ts r with
  | none => rw [eq] at h; exact ⟨fun _ => h,fun _ => rfl⟩
  | some z =>
    obtain ⟨k,E⟩ := z; rw [eq] at h; refine ⟨nofun,?_⟩
    rintro ⟨t,ht,no⟩
    have sub : fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G := fun _ _ edge =>
      h.1.1 ((fromEdgeSet_adj _).mp edge).1
    exact (no ((h.1.2 t (List.mem_toFinset.mpr ht)).mono sub)).elim

/-- **Unrooted Steiner instance.** For a nonempty request choose the first terminal
as the root and use the remaining terminals as demands. With no requests, even on an
empty ambient graph, return cost zero and no edges.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for choosing one
root terminal and taking all the others as source terminals. -/
def steiner : List (Fin n) → Option (ℕ × Finset (Sym2 (Fin n)))
  | [] => some (0,∅)
  | r :: ts => graphSolve G w ts r

/-- **A network spans a set of terminals.** All its edges are original and every pair
of requested vertices is connected. For the empty terminal set the connectivity
condition is vacuous. Unrequested isolated ambient vertices are irrelevant.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for the Steiner
network objective. -/
def Spans (T : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) : Prop :=
  (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ ∀ a ∈ T, ∀ b ∈ T,
    (fromEdgeSet (E : Set (Sym2 (Fin n)))).Reachable a b

omit [DecidableRel G.Adj] in
private lemma spans_cons (r : Fin n) (ts : List (Fin n)) (E : Finset (Sym2 (Fin n))) :
    Spans G (r :: ts).toFinset E ↔ Connects G r ts.toFinset E := by
  constructor
  · rintro ⟨sub,all⟩; exact ⟨sub,fun x hx => all r (by simp) x (by simp [List.mem_toFinset.mp hx])⟩
  · rintro ⟨sub,all⟩
    have atRoot (x) (hx : x ∈ (r :: ts).toFinset) :
        (fromEdgeSet (E : Set (Sym2 (Fin n)))).Reachable r x := by
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | mem
      · exact Reachable.rfl
      · exact all _ (List.mem_toFinset.mpr mem)
    exact ⟨sub,fun x hx y hy => (atRoot x hx).symm.trans (atRoot y hy)⟩

/-- **Exact Steiner tree for a terminal list without a distinguished root.** The solver
returns `none` for disconnected demand; the theorem proves that a disconnected pair exists
rather than returning a pair as data. On success the original edges span the terminals,
contain no cycle, and realize the reported minimum cost against *all*
spanning networks. The empty and singleton demand cases require no positive cost.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for the exact
root-choice objective. The disconnected and empty cases are included here. -/
theorem steiner_spec (ts : List (Fin n)) :
    match steiner G w ts with
    | none => ∃ a ∈ ts, ∃ b ∈ ts, ¬ G.Reachable a b
    | some (k,E) => Spans G ts.toFinset E ∧ (fromEdgeSet (↑E : Set (Sym2 (Fin n)))).IsAcyclic ∧
        (∑ e ∈ E, w e) = k ∧ IsLeast {v | ∃ F, Spans G ts.toFinset F ∧ ∑ e ∈ F, w e = v} k := by
  cases ts with
  | nil =>
    have ok : Spans G ([] : List (Fin n)).toFinset ∅ := ⟨by simp,by simp⟩
    exact ⟨ok,by simp,by simp,⟨∅,ok,by simp⟩,fun _ _ => Nat.zero_le _⟩
  | cons r ts =>
    have h := graphSolve_spec G w ts r
    rw [steiner]; cases eq : graphSolve G w ts r with
    | none =>
      rw [eq] at h; obtain ⟨b,hb,no⟩ := h
      exact ⟨r,List.mem_cons_self,b,List.mem_cons_of_mem _ hb,no⟩
    | some z =>
      obtain ⟨k,E⟩ := z; rw [eq] at h
      obtain ⟨ok,tree,_,cost,best⟩ := h
      have spans := (spans_cons G r ts E).mpr ok
      refine ⟨spans,tree,cost,⟨E,spans,cost⟩,?_⟩
      rintro _ ⟨F,feas,rfl⟩; exact best.2 ⟨F,(spans_cons G r ts F).mp feas,rfl⟩

end GraphSolver

end Cslib.Algorithms.Lean.DreyfusWagner
