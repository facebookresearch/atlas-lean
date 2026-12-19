/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Bounds.Basic
public import MathlibExt.Probability.FiniteTransport

/-!
# Moving integral inventory on a weighted tree

A move sends one unit across a tree edge and is illegal if the source has none.
The solver finds a legal sequence attaining the necessary edge-crossing counts
simultaneously. Tolls need not be strictly positive, and the root is only a choice
of which side of each cut to sum over, not a source or a destination for the goods.
-/

@[expose] public section

namespace SimpleGraph.TreeTransport

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Far side of an edge cut.** Remove one undirected edge and take the vertices
unreachable from the chosen root. In a tree this is precisely the hanging subtree.

Source: Mathey-Prevot and Valette, [Theorem 1.4, p. 3](https://arxiv.org/pdf/2110.02115v1#page=3).
-/
def farSide (r : V) (e : Sym2 V) : Finset V :=
  univ.filter fun x => ¬ (G.deleteEdges {e}).Reachable r x

private abbrev mass (a : V → ℕ) (S : Finset V) := ∑ x ∈ S, a x

/-- **Required crossings of an edge.** The absolute difference of initial and final
stocks on the far side is measured in integral units, not in occupied vertices.

Source: Mathey-Prevot and Valette, [Theorem 1.4, p. 3](https://arxiv.org/pdf/2110.02115v1#page=3).
-/
def load (r : V) (a b : V → ℕ) (e : Sym2 V) : ℕ :=
  Nat.dist (∑ x ∈ farSide G r e, a x) (∑ x ∈ farSide G r e, b x)

/-- **Unchecked one-unit inventory update.** Subtract one at the source in the natural
numbers and add one at the destination. Subtraction at zero stays at zero, so this
function alone need not conserve stock. `replay` first checks availability and adjacency.

Source: Mathey-Prevot and Valette, [§4, pp. 10–12](https://arxiv.org/pdf/2110.02115v1#page=10), for moving mass on
tree edges. The unchecked arithmetic update is defined here. -/
def move (a : V → ℕ) (u v x : V) : ℕ :=
  (a x - (if x = u then 1 else 0)) + (if x = v then 1 else 0)

/-- **Replay a legal transport script.** Each ordered pair denotes one move, checked
against the *current* inventory. Failure returns `none`; success returns the actual
final stock at every vertex.

Source: Mathey-Prevot and Valette, [§4, pp. 10–12](https://arxiv.org/pdf/2110.02115v1#page=10), for transport on
edges. The discrete script checker is supplied here. -/
def replay (a : V → ℕ) : List (V × V) → Option (V → ℕ)
  | [] => some a
  | (u, v) :: rest => if G.Adj u v ∧ 0 < a u then replay (move a u v) rest else none

omit [Fintype V] in
private theorem mass_move (a : V → ℕ) (S : Finset V) {u v : V} (h : 0 < a u) :
    mass (move a u v) S + (if u ∈ S then 1 else 0) = mass a S + (if v ∈ S then 1 else 0) := by
  have point (x : V) :
      move a u v x + (if x = u then 1 else 0) = a x + (if x = v then 1 else 0) := by
    by_cases eq : x = u
    · subst x; simp [move]; omega
    · simp [move,eq]
  have all := sum_congr (s₁ := S) rfl (fun x _ => point x)
  simpa only [sum_add_distrib, sum_ite_eq', mul_one] using all

private lemma mem_side {r x : V} {e : Sym2 V} :
    x ∈ farSide G r e ↔ ¬ (G.deleteEdges {e}).Reachable r x := by simp [farSide]

private lemma other_edge {u v : V} (adj : G.Adj u v) (r : V) {e : Sym2 V} (ne : s(u, v) ≠ e) :
    u ∈ farSide G r e ↔ v ∈ farSide G r e := by
  have edge : (G.deleteEdges {e}).Adj u v := deleteEdges_adj.mpr ⟨adj,ne⟩
  simp only [mem_side]; exact not_congr ⟨(·.trans edge.reachable),(·.trans edge.symm.reachable)⟩

private lemma load_same {a b : V → ℕ} {u v : V} (adj : G.Adj u v) (avail : 0 < a u)
    (r : V) {e : Sym2 V} (ne : s(u, v) ≠ e) : load G r (move a u v) b e = load G r a b e := by
  have h := mass_move a (farSide G r e) (v := v) avail
  simp only [other_edge G adj r ne] at h
  exact congrArg (Nat.dist · _) (Nat.add_right_cancel h)

private lemma load_le_step {a b : V → ℕ} {u v : V} (avail : 0 < a u) (r : V) (e : Sym2 V) :
    load G r a b e ≤ load G r (move a u v) b e + 1 := by
  have h := mass_move a (farSide G r e) (v := v) avail
  unfold mass at h; unfold load Nat.dist; split_ifs at h <;> omega

-- The neighbors' branches partition all vertices except the chosen center.
private def branch (u v : V) : Finset V :=
  univ.filter fun x => (G.deleteEdges {s(u, v)}).Reachable v x

private lemma mem_branch {u v x : V} : x ∈ branch G u v ↔
    (G.deleteEdges {s(u, v)}).Reachable v x := by simp [branch]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma separated (tree : G.IsTree) {u v : V} (adj : G.Adj u v) :
    ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adj)

private lemma neighbor_partition (tree : G.IsTree) (u x : V) (hne : x ≠ u) :
    ∃! v, G.Adj u v ∧ x ∈ branch G u v := by
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath u x
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ v _ hv tail =>
    have no : s(u, v) ∉ tail.edges := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
    refine ⟨v,⟨hv,(mem_branch G).mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨tail,no⟩)⟩,?_⟩
    rintro w ⟨hw,mem⟩
    have absent : ¬ (G.deleteEdges {s(u, w)}).Reachable u x :=
      fun rx => separated G tree hw (rx.trans ((mem_branch G).mp mem).symm)
    simpa using hp.eq_snd_of_mem_edges
      ((Walk.cons hv tail).mem_edges_of_not_reachable_deleteEdges absent)

private lemma branch_sum (tree : G.IsTree) (u : V) (a : V → ℕ) :
    a u + ∑ v ∈ G.neighborFinset u, mass a (branch G u v) = ∑ x, a x := by
  have piece (v : V) : mass a (branch G u v) = ∑ x, if x ∈ branch G u v then a x else 0 := by
    simp [mass]
  simp_rw [piece]; rw [sum_comm]
  have each (x : V) : (∑ v ∈ G.neighborFinset u, if x ∈ branch G u v then a x else 0) =
      if x = u then 0 else a x := by
    by_cases eq : x = u
    · subst x; simp only [ite_true]; apply sum_eq_zero; intro v hv
      have notmem : u ∉ branch G u v := fun h => separated G tree ((G.mem_neighborFinset _ _).mp hv)
        ((mem_branch G).mp h).symm
      simp [notmem]
    · obtain ⟨v,⟨hv,hx⟩,uniq⟩ := neighbor_partition G tree u x eq
      rw [sum_eq_single v]
      · simp [hx,eq]
      · intro w hw ne
        have no : x ∉ branch G u w := fun h => ne (uniq _ ⟨(G.mem_neighborFinset _ _).mp hw,h⟩)
        simp [no]
      · exact fun h => (h ((G.mem_neighborFinset _ _).mpr hv)).elim
  simp_rw [each]
  have pt (x) : (if x = u then a u else 0) + (if x = u then 0 else a x) = a x := by
    split_ifs with h <;> simp_all
  simpa [sum_add_distrib] using sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => pt x)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma reaches_endpoint (tree : G.IsTree) (u v x : V) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x := by
  classical
  by_cases huv : (G.deleteEdges {s(u, v)}).Reachable u x
  · exact Or.inl huv
  right
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath u x
  have mem := p.mem_edges_of_not_reachable_deleteEdges huv
  cases p with
  | nil => simp at mem
  | @cons _ y _ hy tail =>
    obtain rfl : v = y := by simpa using hp.eq_snd_of_mem_edges mem
    exact reachable_deleteEdges_iff_exists_walk.mpr
      ⟨tail,(List.nodup_cons.mp hp.isTrail.edges_nodup).1⟩

private lemma load_branch (tree : G.IsTree) (r : V) (a b : V → ℕ)
    (tot : ∑ x, a x = ∑ x, b x) {u v : V} (adj : G.Adj u v) :
    load G r a b s(u, v) = Nat.dist (mass a (branch G u v)) (mass b (branch G u v)) := by
  let H := G.deleteEdges {s(u, v)}
  by_cases rv : H.Reachable r v
  · have eq : farSide G r s(u, v) = (branch G u v)ᶜ := by
      ext x; rw [mem_side,mem_compl,mem_branch]; exact not_congr ⟨(rv.symm.trans ·),(rv.trans ·)⟩
    unfold load; rw [eq]; have ha := sum_add_sum_compl (branch G u v) a
    have hb := sum_add_sum_compl (branch G u v) b; unfold mass Nat.dist; omega
  · have ru : H.Reachable u r := (reaches_endpoint G tree u v r).resolve_right (fun h => rv h.symm)
    have eq : farSide G r s(u, v) = branch G u v := by
      ext x; rw [mem_side,mem_branch]; constructor
      · intro no
        exact (reaches_endpoint G tree u v x).resolve_left (fun hx => no (ru.symm.trans hx))
      · intro vx rx; exact separated G tree adj (ru.trans (rx.trans vx.symm))
    unfold load; rw [eq]

/-- **Root independence of each cut load on a finite tree.** For inventories of equal
total mass, switching the root across an edge exchanges the two sides of that edge.
Their net stock excesses have opposite signs and hence the same absolute value.
The equality holds for each edge, before choosing any tolls.

Source: Mathey-Prevot and Valette, [Theorem 1.4, p. 3](https://arxiv.org/pdf/2110.02115v1#page=3),
for the root independence of the transport formula. -/
theorem load_root_independent (tree : G.IsTree) (r q : V) (a b : V → ℕ)
    (tot : ∑ x, a x = ∑ x, b x) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    load G r a b e = load G q a b e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have adj : G.Adj u v := mem_edgeFinset.mp he
    exact (load_branch G tree r a b tot adj).trans (load_branch G tree q a b tot adj).symm

private lemma total_move {a : V → ℕ} {u : V} (v : V) (avail : 0 < a u) :
    ∑ x, move a u v x = ∑ x, a x := by simpa [mass] using mass_move a univ (v := v) avail

private lemma improves (tree : G.IsTree) {a b : V → ℕ} (tot : ∑ x, a x = ∑ x, b x)
    {u v : V} (adj : G.Adj u v) (avail : 0 < a u)
    (short : mass a (branch G u v) < mass b (branch G u v)) (r : V) :
    load G r (move a u v) b s(u, v) + 1 = load G r a b s(u, v) := by
  rw [load_branch G tree r _ _ ((total_move v avail).trans tot) adj,
    load_branch G tree r _ _ tot adj]
  have hv : v ∈ branch G u v := (mem_branch G).mpr (Reachable.refl _)
  have hu : u ∉ branch G u v := fun h => separated G tree adj ((mem_branch G).mp h).symm
  have step := mass_move a (branch G u v) (v := v) avail
  simp only [ite_eq_left hv,ite_eq_right hu,add_zero] at step
  unfold Nat.dist; omega

private def descent (a b : V → ℕ) (e : V × V) : Bool := decide
  (G.Adj e.1 e.2 ∧ b e.1 < a e.1 ∧ mass a (branch G e.1 e.2) < mass b (branch G e.1 e.2))

private lemma exists_descent (tree : G.IsTree) {a b : V → ℕ}
    (tot : ∑ x, a x = ∑ x, b x) (ne : a ≠ b) : ∃ e, descent G a b e = true := by
  have ex : ∃ u, b u < a u := by
    by_contra! le
    apply ne; funext x
    exact (sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => le i)).mp tot x (mem_univ _)
  obtain ⟨u,hu⟩ := ex
  have ex' : ∃ v ∈ G.neighborFinset u, mass a (branch G u v) < mass b (branch G u v) := by
    by_contra! ge
    have left := branch_sum G tree u a; have right := branch_sum G tree u b
    have bound := sum_le_sum ge; omega
  obtain ⟨v,adj,lt⟩ := ex'
  exact ⟨(u, v),decide_eq_true ⟨(G.mem_neighborFinset _ _).mp adj,hu,lt⟩⟩

/-- **Edge crossing count of a script.** Count one unit in either direction for every
occurrence of the specified undirected edge. A detour crossing the same edge twice is
charged twice, not cancelled as in a signed flow.

Source: Mathey-Prevot and Valette, [§4, pp. 10–12](https://arxiv.org/pdf/2110.02115v1#page=10), for transport costs
on edges. This count refers to actual unit moves. -/
def crossings (trace : List (V × V)) (e : Sym2 V) : ℕ :=
  trace.countP (fun m => decide (s(m.1, m.2) = e))

/-- **Every feasible script meets every cut lower bound.** Across each edge there must
be at least as many unit moves as the absolute stock discrepancy on the far side.
The bound does not assume that the competitor avoids detours or uses the solver.

Source: Mathey-Prevot and Valette, [Theorem 1.4, p. 3](https://arxiv.org/pdf/2110.02115v1#page=3),
for the tree cut formula; the scriptwise lower bound is proved here. -/
theorem load_le_crossings {a b : V → ℕ} {trace : List (V × V)} (ok : replay G a trace = some b)
    (r : V) (e : Sym2 V) : load G r a b e ≤ crossings trace e := by
  induction trace generalizing a with
  | nil => obtain rfl : a = b := Option.some.inj ok; simp [load,crossings]
  | cons m tail ih =>
    rcases m with ⟨u,v⟩; simp only [replay] at ok
    split at ok <;> rename_i h
    · have tailBound := ih ok
      by_cases eq : s(u, v) = e
      · have bound := load_le_step G (b := b) (v := v) h.2 r e
        simpa [crossings,eq] using bound.trans (Nat.add_le_add_right tailBound 1)
      · rw [← load_same G (b := b) h.1 h.2 r eq]
        simpa [crossings,eq] using tailBound
    · contradiction

/-- **Test for a legal cut-decreasing step.** Check adjacency, a positive current stock
at the source, and a strict decrease in the crossed edge’s discrepancy. The source
need not have a surplus over its own target stock. No toll enters the test.

Source: Mathey-Prevot and Valette, [Theorem 1.4](https://arxiv.org/pdf/2110.02115v1#page=3),
for the edge discrepancy. This discrete step test is proved sufficient here. -/
def goodStep (r : V) (a b : V → ℕ) (m : V × V) : Bool := decide
  (G.Adj m.1 m.2 ∧ 0 < a m.1 ∧
    load G r (move a m.1 m.2) b s(m.1, m.2) < load G r a b s(m.1, m.2))

private lemma exists_good (tree : G.IsTree) (r : V) {a b : V → ℕ}
    (tot : ∑ x, a x = ∑ x, b x) (ne : a ≠ b) : ∃ m, goodStep G r a b m = true := by
  obtain ⟨⟨u,v⟩,ok⟩ := exists_descent G tree tot ne
  obtain ⟨adj,surp,deficit⟩ := of_decide_eq_true ok
  dsimp only at adj surp deficit
  have avail : 0 < a u := by omega
  have drop := improves G tree tot adj avail deficit r
  exact ⟨(u, v),decide_eq_true ⟨adj,avail,by dsimp; omega⟩⟩

private lemma step_count {a b : V → ℕ} {r u v : V} (good : goodStep G r a b (u, v) = true)
    (e : Sym2 V) : load G r (move a u v) b e + (if s(u, v) = e then 1 else 0) = load G r a b e := by
  obtain ⟨adj,avail,imp⟩ := of_decide_eq_true good
  dsimp only at adj avail imp
  by_cases eq : s(u, v) = e
  · subst e; simp only [ite_true]; have bound := load_le_step G (b := b) (v := v) avail r s(u, v)
    change load G r (move a u v) b s(u, v) < load G r a b s(u, v) at imp; omega
  · simpa only [ite_eq_right eq,add_zero] using load_same G (b := b) adj avail r eq

private lemma step_total {a b : V → ℕ} {r u v : V} (good : goodStep G r a b (u, v) = true) :
    (∑ e ∈ G.edgeFinset, load G r (move a u v) b e) + 1 = ∑ e ∈ G.edgeFinset, load G r a b e := by
  have adj : G.Adj u v := (of_decide_eq_true good).1
  have mem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr adj
  have h := sum_congr (s₁ := G.edgeFinset) rfl (fun e _ => step_count G good e)
  simpa only [sum_add_distrib,sum_ite_eq,ite_eq_left mem] using h

/-- **Construct a script for a pair of inventories.** Scan the supplied vertex list for
a legal improving move and repeat, using the initial sum of edge discrepancies as fuel.
The list specifies only a tie order: it may repeat vertices but must contain all of them
for the correctness guarantee. The result is a list of individual unit moves.

Source: Mathey-Prevot and Valette, [§4, pp. 10–12](https://arxiv.org/pdf/2110.02115v1#page=10), for constructive
transport on trees. The discrete cut-decreasing scheduler is supplied here. -/
def plan (r : V) (scan : List V) (a b : V → ℕ) : List (V × V) :=
  go (scan.product scan) a (∑ e ∈ G.edgeFinset, load G r a b e)
where
  /-- **Bounded unit-move scheduler.** Repeatedly take the first legal cut-decreasing
  move in a fixed candidate list until the fuel runs out or no improvement is available.

  Source: Mathey-Prevot and Valette, [§4](https://arxiv.org/pdf/2110.02115v1#page=10), for
  constructive edge transport. This discrete search is verified here. -/
  go (pairs : List (V × V)) (stock : V → ℕ) : ℕ → List (V × V)
    | 0 => []
    | n + 1 => match pairs.find? (goodStep G r stock b) with
      | none => []
      | some (u, v) => (u, v) :: go pairs (move stock u v) n

private theorem go_spec (tree : G.IsTree) (r : V) (b : V → ℕ) (pairs : List (V × V))
    (covers : ∀ m, m ∈ pairs) (a : V → ℕ) (fuel : ℕ) (tot : ∑ x, a x = ∑ x, b x)
    (enough : (∑ e ∈ G.edgeFinset, load G r a b e) ≤ fuel) :
    let trace := plan.go G r b pairs a fuel
    replay G a trace = some b ∧ ∀ e, crossings trace e = load G r a b e := by
  induction fuel generalizing a with
  | zero =>
    have eq : a = b := by
      by_contra ne
      obtain ⟨⟨u,v⟩,good⟩ := exists_good G tree r tot ne
      have drop := step_total G good; omega
    subst b; exact ⟨rfl,fun e => by simp [plan.go,crossings,load]⟩
  | succ n ih =>
    cases hit : pairs.find? (goodStep G r a b) with
    | none =>
      have eq : a = b := by
        by_contra ne
        obtain ⟨m,good⟩ := exists_good G tree r tot ne
        exact List.find?_eq_none.mp hit m (covers m) good
      subst b; simp [plan.go,hit,replay,crossings,load]
    | some m =>
      rcases m with ⟨u,v⟩; have good := List.find?_some hit
      obtain ⟨adj,avail,_⟩ := of_decide_eq_true good
      have drop := step_total G good
      obtain ⟨done,counts⟩ := ih (move a u v) ((total_move v avail).trans tot) (by omega)
      refine ⟨by simpa only [plan.go,hit,replay,ite_eq_left (And.intro adj avail)] using done,?_⟩
      intro e
      simp only [plan.go,hit,crossings,List.countP_cons,decide_eq_true_eq] at counts ⊢
      rw [counts]; exact step_count G good e

/-- **The integral script attains every cut count simultaneously.** For any finite
simple tree, equal total stocks, and a scan list containing every vertex, replay reaches
the target without borrowing. The script crosses each edge exactly its load. The scan
may repeat vertices; its order can change the script but not these counts.

Source: Mathey-Prevot and Valette, [Theorem 1.4](https://arxiv.org/pdf/2110.02115v1#page=3),
for the tree transport formula. Attainment by this legal integral script is proved here. -/
theorem plan_spec (tree : G.IsTree) (r : V) (scan : List V) (covers : ∀ x, x ∈ scan)
    (a b : V → ℕ) (tot : ∑ x, a x = ∑ x, b x) :
    replay G a (plan G r scan a b) = some b ∧
      ∀ e, crossings (plan G r scan a b) e = load G r a b e :=
  go_spec G tree r b _ (fun m => List.mem_product.mpr ⟨covers m.1,covers m.2⟩) a _ tot le_rfl

/-- **On a finite tree, inventory transport is feasible exactly at equal total mass.**
Zero inventories and the one-vertex case are allowed. A change of total stock cannot be obtained by
moving units between vertices.

Source: Mathey-Prevot and Valette, [§1](https://arxiv.org/pdf/2110.02115v1#page=2), for the
equal-mass coupling model. The legal-script characterization is proved here. -/
theorem exists_replay_iff (tree : G.IsTree) (a b : V → ℕ) :
    (∃ trace, replay G a trace = some b) ↔ ∑ x, a x = ∑ x, b x := by
  constructor
  · rintro ⟨trace,ok⟩; induction trace generalizing a with
    | nil => obtain rfl : a = b := Option.some.inj ok; rfl
    | cons m tail ih =>
      rcases m with ⟨u,v⟩; simp only [replay] at ok; split at ok <;> rename_i h
      · exact (total_move v h.2).symm.trans (ih _ ok)
      · contradiction
  · intro tot
    obtain ⟨r⟩ := tree.connected.nonempty
    exact ⟨_,(plan_spec G tree r univ.toList (by simp) a b tot).1⟩

variable {W : Type*} [AddCommMonoid W]

/-- **Total price of a unit-move script.** Add the toll of the undirected edge used
at each step, including every repetition. No distance or coupling oracle is required.

Source: Mathey-Prevot and Valette, [Theorem 1.4](https://arxiv.org/pdf/2110.02115v1#page=3),
for additive edge costs. -/
def scriptCost (w : Sym2 V → W) (trace : List (V × V)) : W :=
  (trace.map (fun m => w s(m.1, m.2))).sum

private lemma cost_tally {a b : V → ℕ} {trace : List (V × V)} (ok : replay G a trace = some b)
    (w : Sym2 V → W) : scriptCost w trace = ∑ e ∈ G.edgeFinset, crossings trace e • w e := by
  induction trace generalizing a with
  | nil => simp [scriptCost,crossings]
  | cons m tail ih =>
    rcases m with ⟨u,v⟩; simp only [replay] at ok; split at ok <;> rename_i h
    · have mem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr h.1
      simp only [scriptCost,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih ok]; simp only [crossings,List.countP_cons,decide_eq_true_eq,add_nsmul]
      simp_rw [ite_smul,one_smul,zero_smul]
      rw [sum_add_distrib,sum_ite_eq,ite_eq_left mem,add_comm]
    · contradiction

/-- **Least integral transport cost on a finite weighted tree.** For inventories of equal
total mass, the minimum over legal scripts is the sum of each toll times the absolute stock
discrepancy over the undirected edges, each counted once. Nonnegative tolls suffice:
in particular a zero-price edge need not have the same crossing count in every optimum.

Source: Mathey-Prevot and Valette, [Theorem 1.4, p. 3](https://arxiv.org/pdf/2110.02115v1#page=3),
for the metric-tree formula for probability measures. The integral script formulation,
general nonnegative tolls and the absence of borrowing are proved here. -/
theorem isLeast_scriptCost [Preorder W] [IsOrderedAddMonoid W] (tree : G.IsTree) (r : V)
    (w : Sym2 V → W) (nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (a b : V → ℕ)
    (tot : ∑ x, a x = ∑ x, b x) :
    IsLeast {c : W | ∃ trace, replay G a trace = some b ∧ scriptCost w trace = c}
      (∑ e ∈ G.edgeFinset, load G r a b e • w e) := by
  obtain ⟨ok,counts⟩ := plan_spec G tree r univ.toList (by simp) a b tot
  refine ⟨⟨_,ok,?_⟩,?_⟩
  · rw [cost_tally G ok]; simp only [counts]
  · rintro _ ⟨trace,ok,rfl⟩; rw [cost_tally G ok]
    exact sum_le_sum (fun e he => nsmul_le_nsmul_left (nonneg e he) (load_le_crossings G ok r e))

/-- **Cost of the executable plan.** On a finite tree with equal total stocks and a scan
containing every vertex, the returned sequence has exactly the stated cut-sum cost.
This equality needs no sign assumption; nonnegativity is needed to compare against detours.

Source: Mathey-Prevot and Valette, [Theorem 1.4](https://arxiv.org/pdf/2110.02115v1#page=3),
for the weighted tree formula; the exact cost of the discrete witness is proved here. -/
theorem plan_cost (tree : G.IsTree) (r : V) (scan : List V) (covers : ∀ x, x ∈ scan)
    (w : Sym2 V → W) (a b : V → ℕ) (tot : ∑ x, a x = ∑ x, b x) :
    scriptCost w (plan G r scan a b) = ∑ e ∈ G.edgeFinset, load G r a b e • w e := by
  obtain ⟨ok,counts⟩ := plan_spec G tree r scan covers a b tot
  rw [cost_tally G ok]; simp only [counts]

open MathlibExt.Probability.FiniteTransport

/-- **Real ground cost from weighted tree cuts.** For two vertices sum the tolls of
edges whose far sides distinguish them. On a tree these are the separating edges.
The indicator difference is zero on the same side and one on opposite sides.

Source: Mathey-Prevot and Valette, [Theorem 1.4, pp. 2–3](https://arxiv.org/pdf/2110.02115v1#page=3),
for edge-additive tree distances and the cut formula. -/
def cutDistance (r : V) (w : Sym2 V → ℝ) (x y : V) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * |(if x ∈ farSide G r e then (1 : ℝ) else 0) -
    (if y ∈ farSide G r e then 1 else 0)|

/-- **The cut ground cost charges exactly the toll on adjacent vertices.** No other
edge separates the two endpoints of a tree edge. Neither strict positivity of the toll
nor a special choice of root is needed for the identity.

Source: Mathey-Prevot and Valette, [§4.1, p. 9](https://arxiv.org/pdf/2110.02115v1#page=9),
for the edge-indicator representation of tree distance. -/
theorem cutDistance_adj (tree : G.IsTree) (r : V) (w : Sym2 V → ℝ) {u v : V} (adj : G.Adj u v) :
    cutDistance G r w u v = w s(u, v) := by
  unfold cutDistance
  rw [sum_eq_single s(u, v)]
  · have sep := separated G tree adj
    rcases reaches_endpoint G tree u v r with ur | vr
    · have hu := ur.symm
      have no : ¬ (G.deleteEdges {s(u, v)}).Reachable r v := fun h => sep (ur.trans h)
      simp [mem_side,hu,no]
    · have hv := vr.symm
      have no : ¬ (G.deleteEdges {s(u, v)}).Reachable r u := fun h => sep (h.symm.trans hv)
      simp [mem_side,hv,no]
  · intro e _ ne; simp only [other_edge G adj r ne.symm,sub_self,abs_zero,mul_zero]
  · exact fun h => (h (mem_edgeFinset.mpr adj)).elim

/-- **Cut lower bound for real transport couplings.** With nonnegative edge tolls, the
cost of any nonnegative matrix with the given row and column sums is at least the
weighted sum of the absolute marginal discrepancies across the cuts. The marginals
need not be normalized. This is a lower bound, not an attainment theorem.

Source: Mathey-Prevot and Valette, [Theorem 1.4, p. 3](https://arxiv.org/pdf/2110.02115v1#page=3),
for the probability formula. The lower bound here applies to general equal-mass marginals. -/
theorem cutSum_le_transportCost (r : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {a b : V → ℝ} {π : V → V → ℝ} (coupling : IsCoupling a b π) :
    (∑ e ∈ G.edgeFinset, w e * |(∑ x ∈ farSide G r e, a x) - (∑ x ∈ farSide G r e, b x)|) ≤
      transportCost (cutDistance G r w) π := by
  let f (e : Sym2 V) (x : V) : ℝ := if x ∈ farSide G r e then 1 else 0
  let d (e : Sym2 V) (x y : V) := |f e x - f e y|
  have event (a : V → ℝ) (e : Sym2 V) : ∑ x, a x * f e x = ∑ x ∈ farSide G r e, a x := by
    simp only [f,mul_ite,mul_one,mul_zero]; simp
  have bound (e : Sym2 V) : |(∑ x ∈ farSide G r e, a x) - (∑ x ∈ farSide G r e, b x)| ≤
      transportCost (d e) π := by
    simpa only [bias,event] using
      bias_le_transportCost (f := f e) (d := d e) coupling (fun _ _ => le_rfl)
  refine (sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (bound e) (hw e he))).trans_eq ?_
  unfold transportCost
  change (∑ e ∈ G.edgeFinset, w e * ∑ x, ∑ y, π x y * d e x y) =
    ∑ x, ∑ y, π x y * ∑ e ∈ G.edgeFinset, w e * d e x y
  simp_rw [mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]; apply sum_congr rfl; intro y _
  exact sum_congr rfl (fun e _ => mul_left_comm ..)

/-- **Cut lower bound for the real earth-mover value.** For probability vectors and
nonnegative edge tolls, the weighted cut sum is at most the infimum over real couplings.
The exact minimum over legal unit scripts is the separate integral result above.

Source: Mathey-Prevot and Valette, [Theorem 1.4, p. 3](https://arxiv.org/pdf/2110.02115v1#page=3),
for the tree formula; Proposition 4.3 (p. 9) gives the coupling lower bound. -/
theorem cutSum_le_earthmover (r : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (a b : {p : V → ℝ // IsDist p}) :
    (∑ e ∈ G.edgeFinset, w e * |(∑ x ∈ farSide G r e, a.1 x) - (∑ x ∈ farSide G r e, b.1 x)|) ≤
      earthmover (cutDistance G r w) a b :=
  le_earthmover (fun _ h => cutSum_le_transportCost G r w hw h)

end SimpleGraph.TreeTransport
