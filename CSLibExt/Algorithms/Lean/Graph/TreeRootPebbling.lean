/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeRootPebbling.Sweep
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Data.List.FinRange

/-!
# Maximum number of pebbles deliverable to a root

Start from one vertex of an ordinary simple graph and grow a rooted order along original
edges. Check that it covers the whole graph, rather than silently dropping a cycle edge or
a component. On a tree, eliminating leaves in reverse discovery order returns both the
maximum pile obtainable at the designated vertex and a legal script attaining it.
-/

public section

namespace Cslib.Algorithms.Lean.TreeRootPebbling

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def extend? (S : Finset (Fin n)) :=
  ((List.finRange n).product (List.finRange n)).find? fun (x,y) =>
    decide (x ∉ S ∧ y ∈ S ∧ G.Adj x y)

private def grow (r : Fin n) : ℕ → List (Fin n × Fin n) → List (Fin n × Fin n)
  | 0,es => es
  | k+1,es => match extend? G (verts r es) with
    | none => es
    | some e => grow r k (e::es)

private lemma extension {S : Finset (Fin n)} {e} (h : extend? G S = some e) :
    e.1 ∉ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2 := by
  unfold extend? at h
  have t := List.find?_some h
  exact of_decide_eq_true t

private def Good (r : Fin n) (es : List (Fin n × Fin n)) :=
  Ordered r es ∧ r ∈ verts r es ∧ (∀ e ∈ es, G.Adj e.1 e.2) ∧
    edges es ⊆ G.edgeFinset ∧ (edges es).card + 1 = (verts r es).card ∧
    ∀ x ∈ verts r es, G.Reachable r x

private lemma push_good {r es x y} (ok : Good G r es)
    (fresh : x ∉ verts r es) (old : y ∈ verts r es) (adj : G.Adj x y) :
    Good G r ((x,y)::es) := by
  obtain ⟨ordered,root,orig,sub,card,reach⟩ := ok
  have absent : s(x, y) ∉ edges es := fun m => fresh (endpoints_mem ordered m).1
  refine ⟨⟨fresh,old,ordered⟩,mem_insert_of_mem root,?_,?_,?_,?_⟩
  · intro e m; rcases List.mem_cons.mp m with rfl | h
    · exact adj
    · exact orig e h
  · exact insert_subset (mem_edgeFinset.mpr adj) sub
  · simp [edges,verts,card_insert_of_notMem absent,card_insert_of_notMem fresh,card]
  · intro z m; rcases mem_insert.mp m with rfl | h
    · exact (reach _ old).trans adj.symm.reachable
    · exact reach _ h

private lemma grow_good (r : Fin n) (k es) (ok : Good G r es) : Good G r (grow G r k es) := by
  induction k generalizing es with
  | zero => exact ok
  | succ k ih =>
    rw [grow]; split
    next => exact ok
    next e he =>
      obtain ⟨x,y⟩ := e; obtain ⟨a,b,c⟩ := extension G he; exact ih _ (push_good G ok a b c)

private lemma spans (r : Fin n) (con : G.Connected) (k es) (ok : Good G r es)
    (room : n - (verts r es).card ≤ k) : verts r (grow G r k es) = univ := by
  induction k generalizing es with
  | zero =>
    change verts r es = univ; apply eq_univ_of_card _; rw [Fintype.card_fin]
    have bd := card_le_univ (verts r es); rw [Fintype.card_fin] at bd; omega
  | succ k ih =>
    rw [grow]; split
    next none =>
      by_contra diff
      have missing : ∃ v, v ∉ verts r es := by
        by_contra! all; exact diff (eq_univ_of_forall all)
      obtain ⟨v,hv⟩ := missing
      obtain ⟨y,hy,x,hx,a⟩ := con.preconnected.exists_adj_of_mem_of_notMem
        (s := (verts r es : Set (Fin n))) ok.2.1 hv
      have no := List.find?_eq_none.mp none (x,y) (by simp)
      change x ∉ verts r es at hx; change y ∈ verts r es at hy
      simp [hx,hy,a.symm] at no
    next e he =>
      obtain ⟨x,y⟩ := e; obtain ⟨out,mem,a⟩ := extension G he
      apply ih _ (push_good G ok out mem a)
      simp only [verts,card_insert_of_notMem out]; omega

private def order (r : Fin n) := grow G r n []
private theorem order_ok (r : Fin n) : Good G r (order G r) :=
  grow_good G r n [] ⟨trivial,by simp [verts],by simp,by simp [edges],by simp [edges,verts],by
    intro x m; obtain rfl := mem_singleton.mp m; exact Reachable.rfl⟩

private theorem covers_iff (r : Fin n) :
    (verts r (order G r) = univ ∧ edges (order G r) = G.edgeFinset) ↔ G.IsTree := by
  obtain ⟨_,_,_,sub,card,reach⟩ := order_ok G r
  constructor
  · rintro ⟨span,all⟩
    have con : G.Connected := (connected_iff_exists_forall_reachable G).mpr
      ⟨r,fun v => reach _ (span ▸ mem_univ v)⟩
    apply isTree_iff_connected_and_card.mpr; refine ⟨con,?_⟩
    rw [span,all] at card; simpa [Nat.card_eq_fintype_card,edgeFinset_card] using card
  · intro tree
    have init : Good G r [] :=
      ⟨trivial,by simp [verts],by simp,by simp [edges],by simp [edges,verts],
      by intro x m; obtain rfl := mem_singleton.mp m; exact Reachable.rfl⟩
    have span := spans G r tree.connected n [] init (Nat.sub_le ..)
    change verts r (order G r) = univ at span; refine ⟨span,eq_of_subset_of_card_le sub ?_⟩
    rw [span,card_univ,Fintype.card_fin] at card; have total := tree.card_edgeFinset
    rw [Fintype.card_fin] at total; omega

/-- **Exact tree-root pebbling with an attaining script.** Given one configuration on
a labeled finite graph and a root, return the greatest attainable root pile and a list of
original directed moves that attains it. Return no answer if the graph is not a tree.

Source: Bergwerf, [§2, Definitions 2.5–2.6](https://arxiv.org/pdf/2303.04590v1#page=12),
for configurations and moves, and [§4, p. 29](https://arxiv.org/pdf/2303.04590v1#page=29),
for greedy directions. The exact fixed-configuration tree algorithm is proved here. -/
def solve (r : Fin n) (c : Fin n → ℕ) : Option (ℕ × List (Fin n × Fin n)) :=
  let es := order G r
  if verts r es = univ ∧ edges es = G.edgeFinset then
    let z := sweep es c
    some (z.2 r,z.1)
  else none

/-- **Attainment and the global upper bound for the supplied tree.** Rejection means
the graph is not a tree. On success the script replays to a configuration with exactly the
returned root count and at most one pebble at each other vertex. Every legal script finishes
with at most the reported root count.

Source: proved here for Bergwerf's [weight-two model, §2](https://arxiv.org/pdf/2303.04590v1#page=12).
The comparison permits moves in either direction on every original edge. -/
theorem solve_spec (r : Fin n) (c : Fin n → ℕ) :
    match solve G r c with
    | none => ¬ G.IsTree
    | some (k,ms) => G.IsTree ∧ (∃ d, replay G c ms = some d ∧ d r = k ∧ ∀ x ≠ r, d x ≤ 1) ∧
        IsGreatest {j | ∃ moves d, replay G c moves = some d ∧ d r = j} k := by
  by_cases yes : verts r (order G r) = univ ∧ edges (order G r) = G.edgeFinset
  · simp only [solve,ite_eq_left yes]
    obtain ⟨ord,_,orig,_⟩ := order_ok G r
    have attained := sweep_replay G (order G r) c orig
    have normal := (sweep_normal r _ ord c).2
    exact ⟨(covers_iff G r).mp yes,⟨_,attained,rfl,fun x ne => normal x (yes.1 ▸ mem_univ x) ne⟩,
      ⟨_,_,attained,rfl⟩,by
      rintro _ ⟨moves,d,played,rfl⟩; exact sweep_bound G r _ ord
        (fun _ _ adj => yes.2 ▸ mem_edgeFinset.mpr adj) played⟩
  · simpa only [solve,ite_eq_right yes] using (mt (covers_iff G r).mpr yes)

/-- **Exact target-count threshold at the root.** For every successful answer, a legal
script delivering at least the specified number to the root exists exactly when that
number is no larger than the returned optimum. This concerns one starting configuration,
not a guarantee uniform over all configurations of the same size.

Source: Bergwerf, [§2, Definitions 2.5–2.6](https://arxiv.org/pdf/2303.04590v1#page=12), for
legal moves; the fixed-configuration multiple-pebble threshold is derived here. -/
theorem target_iff (r : Fin n) (c : Fin n → ℕ) {k ms} (ok : solve G r c = some (k, ms)) (t : ℕ) :
    (∃ moves d, replay G c moves = some d ∧ t ≤ d r) ↔ t ≤ k := by
  have spec := solve_spec G r c; rw [ok] at spec; obtain ⟨_,⟨d,played,eq,_⟩,best⟩ := spec
  exact ⟨fun ⟨l,z,p,le⟩ => le.trans (best.2 ⟨l,z,p,rfl⟩),fun le => ⟨ms,d,played,eq ▸ le⟩⟩

/-- **Tree recognition at the chosen root.** A graph is rejected exactly when it is not
a tree, independently of the starting pebble piles.

Source: the recognition check for the [weight-two pebbling problem](https://arxiv.org/pdf/2303.04590v1#page=12)
is proved here using the connected-graph edge count characterization of a tree. -/
theorem solve_eq_none_iff (r : Fin n) (c : Fin n → ℕ) : solve G r c = none ↔ ¬ G.IsTree := by
  rw [solve]; split
  next yes => simp [(covers_iff G r).mp yes]
  next no => simpa only [eq_self, true_iff] using (mt (covers_iff G r).mpr no)

end Cslib.Algorithms.Lean.TreeRootPebbling
