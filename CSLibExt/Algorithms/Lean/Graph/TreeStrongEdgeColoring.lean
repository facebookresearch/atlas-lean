/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring.Stars
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Data.List.FinRange

/-!
# Optimal strong edge coloring of a tree

A strong edge color class is an induced matching. To partition every tree edge into such
classes, grow the tree from any root. Across each discovery edge extend a whole star, not
just one edge: only the common edge may reuse a color of the parent star. Local rows then
agree on each original edge, and every conflict is contained in one star or two adjacent
stars. The lower bound and the constructed palette have the same size.
-/

public section

namespace Cslib.Algorithms.Lean.TreeStrongEdgeColoring

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private structure State (n : ℕ) where
  seen : Finset (Fin n)
  links : Finset (Sym2 (Fin n))
  row : Fin n → Fin n → ℕ

private def seed (r : Fin n) : State n := ⟨{r},∅,fun _ => rootRow G r⟩
private def add (s : State n) (u v : Fin n) : State n :=
  ⟨insert v s.seen,insert s(u,v) s.links,Function.update s.row v (childRow G u v (s.row u))⟩
private def next? (S : Finset (Fin n)) :=
  ((List.finRange n).product (List.finRange n)).find? fun (u,v) =>
    decide (u ∈ S ∧ v ∉ S ∧ G.Adj u v)
private def grow : ℕ → State n → State n
  | 0,s => s
  | k+1,s => match next? G s.seen with
    | none => s
    | some (u,v) => grow k (add G s u v)

private def Good (r : Fin n) (s : State n) :=
  r ∈ s.seen ∧ s.links ⊆ G.edgeFinset ∧ s.links.card + 1 = s.seen.card ∧
  (∀ x ∈ s.seen, G.Reachable r x) ∧ (∀ x ∈ s.seen, RowOK G x (s.row x)) ∧
  ∀ u v, s(u,v) ∈ s.links → u ∈ s.seen ∧ v ∈ s.seen ∧ Compatible G u v (s.row u) (s.row v)

private theorem seed_ok (r : Fin n) : Good G r (seed G r) := by
  refine ⟨by simp [seed],by simp [seed],by simp [seed],?_,?_,by simp [seed]⟩
  · intro x m; obtain rfl := mem_singleton.mp m; exact Reachable.rfl
  · intro x m; obtain rfl := mem_singleton.mp m; exact rootRow_ok G x

omit [DecidableRel G.Adj] in
private theorem reverse_link {u v : Fin n} {l r} (h : Compatible G u v l r) :
    Compatible G v u r l :=
  ⟨h.1.symm,fun x y a b eq => (h.2 y x b a eq.symm).symm⟩

private theorem add_ok {r s u v} (ok : Good G r s) (old : u ∈ s.seen) (new : v ∉ s.seen)
    (adj : G.Adj u v) : Good G r (add G s u v) := by
  obtain ⟨start,sub,count,reach,rows,links⟩ := ok
  have absent : s(u,v) ∉ s.links := fun m => new (links u v m).2.1
  obtain ⟨fresh,compat⟩ := childRow_ok G adj (rows u old)
  have kept {x} (hx : x ∈ s.seen) : (add G s u v).row x = s.row x :=
    Function.update_of_ne (show x ≠ v from fun eq => new (eq ▸ hx)) ..
  have made : (add G s u v).row v = childRow G u v (s.row u) := Function.update_self ..
  refine ⟨mem_insert_of_mem start,insert_subset (mem_edgeFinset.mpr adj) sub,?_,?_,?_,?_⟩
  · simp [add,card_insert_of_notMem new,card_insert_of_notMem absent,count]
  · intro x m; rcases mem_insert.mp m with rfl | hx
    · exact (reach _ old).trans adj.reachable
    · exact reach _ hx
  · intro x m; rcases mem_insert.mp m with rfl | hx
    · rw [made]; exact fresh
    · rw [kept hx]; exact rows x hx
  · intro x y m; rcases mem_insert.mp m with eq | mem
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨mem_insert_of_mem old,mem_insert_self ..,kept old ▸ made ▸ compat⟩
      · refine ⟨mem_insert_self ..,mem_insert_of_mem old,?_⟩
        rw [made,kept old]; exact reverse_link G compat
    · obtain ⟨mx,my,h⟩ := links x y mem
      exact ⟨mem_insert_of_mem mx,mem_insert_of_mem my,kept mx ▸ kept my ▸ h⟩

private theorem chosen {S : Finset (Fin n)} {e} (h : next? G S = some e) :
    e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2 := by
  unfold next? at h; have m := List.find?_some h; exact of_decide_eq_true m

private theorem grow_ok {r} (k : ℕ) (s : State n) (ok : Good G r s) : Good G r (grow G k s) := by
  induction k generalizing s with
  | zero => exact ok
  | succ k ih =>
    rw [grow]; split
    next => exact ok
    next u v found =>
      obtain ⟨old,new,a⟩ := chosen G found; exact ih _ (add_ok G ok old new a)

private theorem spans {r} (con : G.Connected) (k : ℕ) (s : State n) (ok : Good G r s)
    (room : n - s.seen.card ≤ k) : (grow G k s).seen = univ := by
  induction k generalizing s with
  | zero =>
    apply eq_univ_of_card; change s.seen.card = Fintype.card (Fin n); rw [Fintype.card_fin]
    have bd := card_le_univ s.seen; rw [Fintype.card_fin] at bd; omega
  | succ k ih =>
    rw [grow]; split
    next no =>
      apply eq_univ_of_forall; intro v; by_contra out
      obtain ⟨x,m,y,nm,a⟩ := con.preconnected.exists_adj_of_mem_of_notMem
        (s := (s.seen : Set (Fin n))) ok.1 out
      change x ∈ s.seen at m; change y ∉ s.seen at nm
      have deny := List.find?_eq_none.mp no (x,y) (by simp)
      simp [m,nm,a] at deny
    next u v found =>
      obtain ⟨old,new,a⟩ := chosen G found; apply ih _ (add_ok G ok old new a)
      simp only [add,card_insert_of_notMem new]; omega

private def complete (r : Fin n) := grow G n (seed G r)
private theorem covers_iff (r : Fin n) :
    ((complete G r).seen = univ ∧ (complete G r).links = G.edgeFinset) ↔ G.IsTree := by
  let s := complete G r
  obtain ⟨_,sub,count,reach,_⟩ := grow_ok G n _ (seed_ok G r)
  constructor
  · rintro ⟨all,edges⟩
    have con : G.Connected := (connected_iff_exists_forall_reachable G).mpr
      ⟨r,fun v => reach _ (all ▸ mem_univ v)⟩
    apply isTree_iff_connected_and_card.mpr; refine ⟨con,?_⟩
    change s.links.card + 1 = s.seen.card at count; change s.seen = univ at all
    change s.links = G.edgeFinset at edges; rw [all,edges] at count
    simpa [Nat.card_eq_fintype_card,edgeFinset_card] using count
  · intro tree
    have all := spans G tree.connected n _ (seed_ok G r) (Nat.sub_le ..)
    refine ⟨all,eq_of_subset_of_card_le sub ?_⟩
    rw [all,card_univ,Fintype.card_fin] at count; have total := tree.card_edgeFinset
    rw [Fintype.card_fin] at total; change (complete G r).links.card + 1 = n at count; omega

private def pigment (s : State n) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v => if u ≤ v then s.row u v else s.row v u,by
    intro u v; rcases lt_trichotomy u v with h | rfl | h
    · simp [h.le,not_le.mpr h]
    · rfl
    · simp [h.le,not_le.mpr h]⟩

private theorem pigment_spec {r} {s : State n} (ok : Good G r s) (all : s.seen = univ)
    (allEdges : s.links = G.edgeFinset) :
    Strong G (pigment s) ∧ Uses G (starBound G) (pigment s) := by
  obtain ⟨_,_,_,_,rows,links⟩ := ok
  have row (u) := rows u (all ▸ mem_univ u)
  have link {u v} (a : G.Adj u v) := (links u v (allEdges ▸ mem_edgeFinset.mpr a)).2.2
  have col {u v} (a : G.Adj u v) : pigment s s(u,v) = s.row u v := by
    change (if u ≤ v then s.row u v else s.row v u) = s.row u v
    split <;> first | rfl | exact (link a).1.symm
  constructor
  · intro u x v y ax ay near eq; rw [col ax,col ay] at eq
    rcases near with rfl | uv
    · exact congrArg (fun b => s(u,b)) ((row u).2 ((G.mem_neighborFinset _ _).mpr ax)
        ((G.mem_neighborFinset _ _).mpr ay) eq)
    · obtain ⟨rfl,rfl⟩ := (link uv).2 x y ax ay eq; exact Sym2.eq_swap
  · intro u v a; rw [col a]; exact (row u).1 _ a

/-- **Optimal strong edge coloring of a finite tree.** Starting at any supplied root,
color every original undirected edge, returning a palette size and a labeling. Reject
non-trees, including disconnected graphs. A singleton uses zero colors. Labels on nonedges
are not part of the coloring.

Source: Kloks, Ung and Wang, [§2, Theorem 4, (1), printed p. 4](https://arxiv.org/pdf/1110.3583v2#page=5),
for the tree palette formula. The explicit compatible-star construction is proved here. -/
def solve (r : Fin n) : Option (ℕ × (Sym2 (Fin n) → ℕ)) :=
  let s := complete G r
  if s.seen = univ ∧ s.links = G.edgeFinset then some (starBound G,pigment s) else none

/-- **The closed-form index and an attaining partition of the edges.** For every success,
the returned size is the maximum endpoint-degree sum minus one (zero on an edgeless tree),
the returned labeling is strong and uses that palette, and every other strong coloring
needs at least that many colors. Rejection means the graph is not a tree.

Source: Kloks et al., [§2, Theorem 4, (1)](https://arxiv.org/pdf/1110.3583v2#page=5), for
the tree strong chromatic index; the original-edge witness is constructed here. -/
theorem solve_spec (r : Fin n) : match solve G r with
    | none => ¬ G.IsTree
    | some (k,c) => G.IsTree ∧ k = starBound G ∧ Strong G c ∧ Uses G k c ∧
        IsLeast {t | ∃ z, Strong G z ∧ Uses G t z} k := by
  by_cases yes : (complete G r).seen = univ ∧ (complete G r).links = G.edgeFinset
  · simp only [solve,ite_eq_left yes]
    obtain ⟨valid,bound⟩ := pigment_spec G (grow_ok G n _ (seed_ok G r)) yes.1 yes.2
    exact ⟨(covers_iff G r).mp yes,trivial,valid,bound,⟨_,valid,bound⟩,
      fun _ ⟨_,v,b⟩ => starBound_le G v b⟩
  · simpa only [solve,ite_eq_right yes] using mt (covers_iff G r).mpr yes

/-- **Exact recognition of a tree.** The rooted solver rejects exactly those graphs
that are not trees, rather than optimizing on a proper spanning subgraph.

Source: the recognition check used with Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5),
is proved here using the edge count of a finite connected graph. -/
theorem solve_eq_none_iff (r : Fin n) : solve G r = none ↔ ¬ G.IsTree := by
  rw [solve]; split
  next yes => simp [(covers_iff G r).mp yes]
  next no => simpa only [eq_self,true_iff] using (mt (covers_iff G r).mpr no)

/-- **Tree palette threshold independent of the root.** For every tree, including a
singleton, its original edges have a strong coloring in $k$ available colors exactly when
$k$ is at least the maximum of the incident degree sums minus one.

Source: Kloks et al., [§2, Theorem 4, (1)](https://arxiv.org/pdf/1110.3583v2#page=5). -/
theorem strong_iff (tree : G.IsTree) (k : ℕ) :
    (∃ c, Strong G c ∧ Uses G k c) ↔ starBound G ≤ k := by
  constructor
  · rintro ⟨c,h,b⟩; exact starBound_le G h b
  · intro le; obtain ⟨r⟩ := tree.connected.nonempty
    have spec := solve_spec G r; cases h : solve G r with
    | none => exact ((solve_eq_none_iff G r).mp h tree).elim
    | some z =>
      obtain ⟨t,c⟩ := z; rw [h] at spec; obtain ⟨_,rfl,v,b,_⟩ := spec
      exact ⟨c,v,fun x y m => (b x y m).trans_le le⟩

end Cslib.Algorithms.Lean.TreeStrongEdgeColoring
