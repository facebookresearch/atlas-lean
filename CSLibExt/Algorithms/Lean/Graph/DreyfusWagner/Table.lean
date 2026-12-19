/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.Order.Monoid.WithTop

/-!
# Dreyfus–Wagner exact Steiner tree dynamic programming

Use all ambient vertices as possible junctions. A state attaches a subset of terminals
to a root vertex, not necessarily a terminal. Joining two smaller states at a common
vertex and then relaxing the root through a shortest path is an exact recurrence.

Source: Hougardy, Silvanus and Vygen, [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3),
attribute the classical increasing-cardinality algorithm to Dreyfus and Wagner and describe
the related variant of Erickson, Monma and Veinott. The abstract plan certificate is proved here.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.DreyfusWagner

open Finset

variable {V : Type*} [DecidableEq V] {W : Type*}

/-- **Reconstructed Steiner branching plan.** A tip demands its vertex. A fork joins
two children at a specified ambient junction; the incoming link is a shortest-path
link from the caller's root. The empty plan has no demand or link. Junctions need not
be terminals, and repeated zero-length links are harmless.

Source: Hougardy, Silvanus and Vygen, [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for
rooted terminal-subset labels and their path and merge operations. -/
inductive Plan (V : Type*) where
  /-- No terminal demand. -/
  | empty
  /-- Connect the root to one terminal. -/
  | tip (vertex : V)
  /-- Connect to the junction and serve both child plans there. -/
  | fork (junction : V) (left right : Plan V)
  deriving Repr, DecidableEq

/-- **Demands covered by a branching plan.** These are the tip labels; junctions are
permitted routing sites and need not themselves have been requested.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for terminal subsets. -/
def Plan.leaves : Plan V → Finset V
  | .empty => ∅
  | .tip t => {t}
  | .fork _ p q => p.leaves ∪ q.leaves

/-- **Length of a plan from its attachment vertex.** Charge the link to the junction
and the two child lengths there. In a graph the links use shortest-path distances;
expansion and deduplication of edges can only lower the cost.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for extending
labels along paths and adding the two costs at a merge. -/
def Plan.cost [AddMonoid W] (d : V → V → W) (r : V) : Plan V → W
  | .empty => 0
  | .tip t => d r t
  | .fork u p q => d r u + (p.cost d u + q.cost d u)

variable [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]

private def Best (d : V → V → W) (S : Finset V) (r : V) (z : W × Plan V) : Prop :=
  z.2.leaves = S ∧ z.1 = z.2.cost d r ∧ ∀ p : Plan V, S ⊆ p.leaves → z.1 ≤ p.cost d r

omit [DecidableEq V] in
private lemma plan_nonneg {d : V → V → W} (nonneg : ∀ a b, 0 ≤ d a b) (p : Plan V) (r : V) :
    0 ≤ p.cost d r := by
  induction p generalizing r with
  | empty => exact le_rfl
  | tip t => exact nonneg _ _
  | fork u p q hp hq => exact add_nonneg (nonneg _ _) (add_nonneg (hp u) (hq u))

private lemma tip_le {d : V → V → W} (nonneg : ∀ a b, 0 ≤ d a b)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (p : Plan V) (r t : V) (ht : t ∈ p.leaves) :
    d r t ≤ p.cost d r := by
  induction p generalizing r with
  | empty => simp [Plan.leaves] at ht
  | tip a => obtain rfl : t = a := mem_singleton.mp ht; exact le_rfl
  | fork u p q hp hq =>
    apply (tri r u t).trans; apply add_le_add_right
    rcases mem_union.mp ht with h | h
    · exact (hp u h).trans (le_add_of_nonneg_right (plan_nonneg nonneg q u))
    · exact (hq u h).trans (le_add_of_nonneg_left (plan_nonneg nonneg p u))

/-- **Proper terminal splits.** Enumerate the nonempty proper subsets of a subproblem,
retaining both orientations. For a split `A` the partner is the disjoint complement
`S \ A`. Repeated entries in the input list may enumerate the same split more than once.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for disjoint
terminal-label merges. -/
def splits (xs : List V) : List (Finset V) :=
  (xs.sublists.map List.toFinset).filter fun A => decide (A.Nonempty ∧ A ≠ xs.toFinset)

private lemma split_iff {xs : List V} {A : Finset V} : A ∈ splits xs ↔
    A ⊆ xs.toFinset ∧ A.Nonempty ∧ A ≠ xs.toFinset := by
  constructor
  · rintro h; obtain ⟨src,good⟩ := List.mem_filter.mp h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp src
    exact ⟨fun x hx => List.mem_toFinset.mpr
      ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hx)),
      of_decide_eq_true good⟩
  · rintro ⟨sub,non,proper⟩
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨non,proper⟩⟩
    refine List.mem_map.mpr ⟨xs.filter (· ∈ A),List.mem_sublists.mpr (List.filter_sublist ..),?_⟩
    ext x; simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩

private lemma halves {S A : Finset V} (sub : A ⊆ S) (ha : A.Nonempty) (ne : A ≠ S) :
    A.card < S.card ∧ (S \ A).card < S.card := by
  refine ⟨card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩),?_⟩
  rw [card_sdiff_of_subset sub]; have := ha.card_pos; have := card_le_card sub; omega

/-- **Best merge at a junction.** Combine cached plans for nonempty proper parts of
one terminal set. Minimize the sum of the two supplied labels at that junction; transport
from the root is charged separately. When there is no proper split, return `(0, .empty)`.
The function trusts the supplied child labels.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for subset joins. -/
def mergeAt (xs : List V) (get : Finset V → V → W × Plan V) (u : V) : W × Plan V :=
  let options := (splits xs).map fun A =>
    let p := get A u
    let q := get (xs.toFinset \ A) u
    (p.1 + q.1,Plan.fork u p.2 q.2)
  (options.minOn? Prod.fst).getD (0,.empty)

/-- **Root relaxation of a merged terminal subset.** Minimize the link cost `d r u` plus
the supplied merge cost over the junctions in the input list, retaining the selected plan.
The empty list gives `(0, .empty)`. To minimize over all ambient junctions, the caller
must provide a merge label for each of them.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for root shifts. -/
def relax (d : V → V → W) (merges : List (V × (W × Plan V))) (r : V) : W × Plan V :=
  let choices := merges.map fun (u,p) => (d r u + p.1,p.2)
  (choices.minOn? Prod.fst).getD (0,.empty)

omit [AddCommMonoid W] [IsOrderedAddMonoid W] in
private lemma min_spec {β : Type*} {l : List (W × β)} (fallback : W × β) (non : l ≠ []) :
    let z := (l.minOn? Prod.fst).getD fallback
    z ∈ l ∧ ∀ p ∈ l, z.1 ≤ p.1 := by
  rw [List.minOn?_eq_some_minOn non]
  exact ⟨List.minOn_mem,fun p hp => List.apply_minOn_le_of_mem (f := Prod.fst) hp⟩

omit [IsOrderedAddMonoid W] in
private lemma merge_spec (d : V → V → W) (xs : List V) (room : (splits xs) ≠ [])
    (get : Finset V → V → W × Plan V)
    (prev : ∀ A ⊆ xs.toFinset, A.card < xs.toFinset.card → ∀ r, Best d A r (get A r))
    (u : V) : let z := mergeAt xs get u
    (∃ p q, z.2 = .fork u p q ∧ z.1 = p.cost d u + q.cost d u ∧ p.leaves ∪ q.leaves = xs.toFinset) ∧
    ∀ A ∈ splits xs, z.1 ≤ (get A u).1 + (get (xs.toFinset \ A) u).1 := by
  let make (A : Finset V) := ((get A u).1 + (get (xs.toFinset \ A) u).1,
    Plan.fork u (get A u).2 (get (xs.toFinset \ A) u).2)
  have non : (List.map make (splits xs)) ≠ [] := by simpa using room
  obtain ⟨mem,best⟩ := min_spec (0,Plan.empty) non
  obtain ⟨A,ha,eq⟩ := List.mem_map.mp mem; obtain ⟨sub,non,ne⟩ := split_iff.mp ha
  have sizes := halves sub non ne
  obtain ⟨ls,lc,_⟩ := prev A sub sizes.1 u; obtain ⟨rs,rc,_⟩ := prev _ sdiff_subset sizes.2 u
  refine ⟨⟨_,_,(congrArg Prod.snd eq).symm,?_,?_⟩,
    fun A h => best _ (List.mem_map_of_mem (f := make) h)⟩
  · exact (congrArg Prod.fst eq).symm.trans (congrArg₂ (· + ·) lc rc)
  · rw [ls,rs]; exact union_sdiff_of_subset sub

omit [DecidableEq V] [IsOrderedAddMonoid W] in
private lemma relax_spec (d : V → V → W) (sites : List V) (all : ∀ v, v ∈ sites)
    (m : V → W × Plan V) (r : V) : let z := relax d (sites.map fun u => (u,m u)) r
    (∃ u, z.1 = d r u + (m u).1 ∧ z.2 = (m u).2) ∧ ∀ u, z.1 ≤ d r u + (m u).1 := by
  let f (u : V) := (d r u + (m u).1,(m u).2)
  have mem := List.mem_map_of_mem (f := f) (all r)
  have eq := min_spec (0,Plan.empty) (List.ne_nil_of_mem mem)
  simp only [relax,List.map_map,Function.comp_def]; change (∃ u, _ = (f u).1 ∧ _ = (f u).2) ∧ _
  obtain ⟨u,hu,hit⟩ := List.mem_map.mp eq.1
  exact ⟨⟨u,(congrArg Prod.fst hit).symm,(congrArg Prod.snd hit).symm⟩,
    fun u => eq.2 _ (List.mem_map_of_mem (all u))⟩

private lemma merged_best (d : V → V → W) (nn : ∀ a b, 0 ≤ d a b)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (sites xs : List V) (all : ∀ v, v ∈ sites)
    (big : 1 < xs.toFinset.card) (get : Finset V → V → W × Plan V)
    (prev : ∀ A ⊆ xs.toFinset, A.card < xs.toFinset.card → ∀ r, Best d A r (get A r)) (r : V) :
    Best d xs.toFinset r (relax d (sites.map fun u => (u,mergeAt xs get u)) r) := by
  let S := xs.toFinset
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < S.card from lt_trans Nat.zero_lt_one big)
  have one : ({t} : Finset V) ∈ splits xs := split_iff.mpr ⟨singleton_subset_iff.mpr ht,
    singleton_nonempty _,fun eq => by simp [← eq] at big⟩
  have m := merge_spec d xs (List.ne_nil_of_mem one) get prev
  let f (v : V) := relax d (sites.map (fun u => (u,mergeAt xs get u))) v
  have spec := relax_spec d sites all (mergeAt xs get)
  obtain ⟨u,price,plan⟩ := (spec r).1
  obtain ⟨p,q,shape,total,terms⟩ := (m u).1
  have shift (x y : V) : (f x).1 ≤ d x y + (f y).1 := by
    obtain ⟨z,cost,_⟩ := (spec y).1
    calc (f x).1 ≤ d x z + (mergeAt xs get z).1 := (spec x).2 z
         _ ≤ (d x y + d y z) + _ := add_le_add_left (tri ..) _
         _ = _ := by change _ = d x y + (relax ..).1; rw [cost,add_assoc]
  refine ⟨by rw [plan,shape]; exact terms,by rw [price,plan,shape,total]; rfl,?_⟩
  clear price plan shape total terms p q u
  intro competitor
  induction competitor generalizing r with
  | empty =>
    intro h; have bound := card_le_card h; simp only [Plan.leaves,card_empty] at bound; omega
  | tip v => intro h; have := card_le_card h; simp [Plan.leaves] at this; omega
  | fork v p q ihp ihq =>
    intro covers; change S ⊆ p.leaves ∪ q.leaves at covers
    change (f r).1 ≤ d r v + (p.cost d v + q.cost d v)
    by_cases hp : S ⊆ p.leaves
    · have le := (ihp v hp).trans (le_add_of_nonneg_right (plan_nonneg nn q v))
      exact (shift r v).trans (add_le_add_right le _)
    by_cases hq : S ⊆ q.leaves
    · have le := (ihq v hq).trans (le_add_of_nonneg_left (plan_nonneg nn p v))
      exact (shift r v).trans (add_le_add_right le _)
    let A := S ∩ p.leaves
    have Bq : S \ A ⊆ q.leaves := by
      intro x hx; obtain ⟨sx,no⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (covers sx)).resolve_left (fun px => no (mem_inter.mpr ⟨sx,px⟩))
    have Apos : A.Nonempty := by
      by_contra! he; apply hq; intro x hx; apply Bq; simpa [he] using hx
    have small : A ≠ S := fun eq => hp (eq ▸ inter_subset_right)
    have ha : A ∈ splits xs := split_iff.mpr ⟨inter_subset_left,Apos,small⟩
    have lt := halves (show A ⊆ S from inter_subset_left) Apos small
    have l := (prev A inter_subset_left lt.1 v).2.2 p inter_subset_right
    have h := (prev (S \ A) sdiff_subset lt.2 v).2.2 q Bq
    exact ((spec r).2 v).trans (add_le_add_right (((m v).2 A ha).trans (add_le_add l h)) _)

/-- **Dreyfus–Wagner column for a terminal subset.** An empty input list gives zero;
a one-entry list gives the supplied link length to that terminal. Longer lists use a merge
at each supplied junction followed by root relaxation. The cases are selected by list
length, not the number of distinct terminals. Correct optimal labels require duplicate-free
demands, all ambient sites, valid link costs, and correct smaller-subset labels.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for the classical
increasing-subset-size algorithm, not the paper's pruned Dijkstra–Steiner variant. -/
def column (d : V → V → W) (sites xs : List V) (get : Finset V → V → W × Plan V) :
    List (V × (W × Plan V)) :=
  match xs with
  | [] => sites.map fun r => (r,(0,.empty))
  | [t] => sites.map fun r => (r,(d r t,.tip t))
  | a :: b :: ts =>
    let merges := sites.map fun u => (u,mergeAt (a :: b :: ts) get u)
    sites.map fun r => (r,relax d merges r)

/-- **Read a cached rooted subset state.** The stored keys are the terminal set and
the attachment vertex. Lookup returns the first matching subset and then its first matching
vertex entry. A missing subset or vertex returns `(0, .empty)`, not an infeasibility flag.

Source: Hougardy et al., [§2](https://arxiv.org/pdf/1406.0492v3#page=3), for labels indexed by
vertex and terminal subset. -/
def readState (tab : List (Finset V × List (V × (W × Plan V)))) (S : Finset V) (r : V) :
    W × Plan V := (((tab.lookup S).getD []).lookup r).getD (0,.empty)

/-- **Materialized subset dynamic program.** Keep all smaller cardinality layers so
both parts of a split are available. At stage `k` the table contains columns for
subsets of sizes at most `k`. A duplicate-free terminal list enumerates each subset
of a given size once. Lookup is by association list; no constant-time lookup is claimed.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for the
Dreyfus–Wagner subset table. -/
def table (d : V → V → W) (sites ts : List V) : ℕ → List (Finset V × List (V × (W × Plan V)))
  | 0 => [(∅,sites.map fun u => (u,(0,.empty)))]
  | k+1 =>
    let old := table d sites ts k
    ((ts.sublistsLen (k+1)).map fun xs => (xs.toFinset,column d sites xs (readState old))) ++ old

private lemma lookup_witness {α β κ : Type*} [DecidableEq κ] (key : α → κ) (val : α → β)
    (xs : List α) (s : κ) (has : ∃ x ∈ xs, key x = s) :
    ∃ x ∈ xs, key x = s ∧ (xs.map fun x => (key x,val x)).lookup s = some (val x) := by
  induction xs with
  | nil => simp at has
  | cons a t ih =>
    by_cases eq : key a = s
    · exact ⟨a,List.mem_cons_self,eq,by simp [eq]⟩
    · obtain ⟨b,mem,he⟩ := has
      obtain ⟨x,hx,k,found⟩ := ih ⟨b,(List.mem_cons.mp mem).resolve_left (fun h => eq (h ▸ he)),he⟩
      have skip : (s == key a) = false := by simpa using Ne.symm eq
      exact ⟨x,List.mem_cons_of_mem _ hx,k,by simpa [List.lookup,skip] using found⟩

omit [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W] in
private lemma lookup_sites (sites : List V) (f : V → W × Plan V) (r : V) (h : r ∈ sites) :
    (sites.map fun u => (u,f u)).lookup r = some (f r) := by
  obtain ⟨u,_,eq,hit⟩ := lookup_witness id f sites r ⟨r,h,rfl⟩; obtain rfl : u = r := eq; exact hit

private lemma col_best (d : V → V → W) (nn : ∀ a b, 0 ≤ d a b)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (sites xs : List V) (all : ∀ v, v ∈ sites)
    (nd : xs.Nodup) (get : Finset V → V → W × Plan V)
    (prev : ∀ A ⊆ xs.toFinset, A.card < xs.toFinset.card → ∀ r, Best d A r (get A r)) (r : V) :
    Best d xs.toFinset r (((column d sites xs get).lookup r).getD (0,.empty)) := by
  cases xs with
  | nil =>
    simp only [column,lookup_sites _ _ _ (all r),Option.getD_some,List.toFinset_nil]
    exact ⟨rfl,rfl,fun p _ => plan_nonneg nn p r⟩
  | cons a t => cases t with
    | nil =>
      simp only [column,lookup_sites _ _ _ (all r),Option.getD_some,List.toFinset_cons,
        List.toFinset_nil,insert_empty_eq]
      exact ⟨rfl,rfl,fun p h => tip_le nn tri p r a (h (mem_singleton_self _))⟩
    | cons b ts =>
      simp only [column,lookup_sites _ _ _ (all r),Option.getD_some]
      apply merged_best d nn tri sites _ all _ get prev r
      rw [List.toFinset_card_of_nodup nd]; simp

private lemma states_best (d : V → V → W) (nn : ∀ a b, 0 ≤ d a b)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (sites ts : List V) (all : ∀ v, v ∈ sites)
    (nd : ts.Nodup) (k : ℕ) : ∀ S ⊆ ts.toFinset, S.card ≤ k → ∀ r,
      Best d S r (readState (table d sites ts k) S r) := by
  induction k with
  | zero =>
    intro S _ sz r; obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero sz)
    have hit := lookup_sites sites (fun _ => ((0 : W),Plan.empty)) r (all r)
    simpa [Best,readState,table,hit,Plan.leaves,Plan.cost] using
      (fun (p : Plan V) (_ : (∅ : Finset V) ⊆ p.leaves) => plan_nonneg nn p r)
  | succ k ih =>
    intro S sub sz r
    let old := table d sites ts k
    let col (xs : List V) := column d sites xs (readState old)
    let ls := ts.sublistsLen (k+1)
    let newRows := ls.map fun xs => (xs.toFinset,col xs)
    change Best d S r (readState (newRows ++ old) S r)
    by_cases big : S.card = k+1
    · let xs := ts.filter (fun x => decide (x ∈ S))
      have eq : xs.toFinset = S := by
        ext x; simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
        exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩
      have len : xs.length = k+1 := by rw [← List.toFinset_card_of_nodup (nd.filter _),eq,big]
      have within : xs ∈ ls := List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩
      obtain ⟨q,hq,key,found⟩ := lookup_witness List.toFinset col ls S ⟨xs,within,eq⟩
      have hit : newRows.lookup S = some (col q) := found
      simp only [readState,List.lookup_append,hit,Option.some_or,Option.getD_some]
      rw [← key]; apply col_best d nn tri sites q all ((List.mem_sublistsLen.mp hq).1.nodup nd)
      intro A small lt v; rw [key] at small lt; exact ih A (small.trans sub) (by omega) v
    · have no : newRows.lookup S = none := by
        apply List.lookup_eq_none_iff.mpr; intro p hp
        obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hp
        obtain ⟨subset,len⟩ := List.mem_sublistsLen.mp hx
        have card := List.toFinset_card_of_nodup (subset.nodup nd)
        have ne : S ≠ xs.toFinset := fun eq =>
          big ((congrArg Finset.card eq).trans (card.trans len))
        simpa using ne
      simpa only [readState,List.lookup_append,no,Option.none_or] using ih S sub (by omega) r

/-- **Exact rooted Steiner branching solver.** The root is automatically required;
`terminals` lists additional demands, optionally including the root. Duplicates are
removed. For nonnegative link costs satisfying the triangle inequality and a site list
covering every ambient vertex, the result is a minimum cost and a plan with exactly
those terminal tips. The solver does not complete a partial site list or compute distances.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for the root-terminal
formulation and Dreyfus–Wagner labels. -/
def solve (d : V → V → W) (sites terminals : List V) (root : V) : W × Plan V :=
  let ts := terminals.dedup
  readState (table d sites ts ts.length) ts.toFinset root

/-- **Optimality of the rooted branching plan.** Suppose the site list covers every
ambient vertex and the link costs are nonnegative and satisfy the triangle inequality.
The returned plan has exactly the requested tip set and its cost is the reported value.
No plan covering those tips, even one with extra or repeated tips, has lower cost.
Symmetry and a zero diagonal are not required for this plan-level statement.

Source: Hougardy et al., [§2, pp. 3–4](https://arxiv.org/pdf/1406.0492v3#page=3), for the exact
subset recurrence. The plan-level certificate applies to the graph reconstruction. -/
theorem solve_plan (d : V → V → W) (nn : ∀ a b, 0 ≤ d a b) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (sites ts : List V) (all : ∀ v, v ∈ sites) (r : V) : let z := solve d sites ts r
    z.2.leaves = ts.toFinset ∧ z.1 = z.2.cost d r ∧
      ∀ p : Plan V, ts.toFinset ⊆ p.leaves → z.1 ≤ p.cost d r := by
  simpa only [Best,solve,List.toFinset_dedup] using states_best d nn tri sites ts.dedup all
    (List.nodup_dedup _) _ _ Subset.rfl (List.toFinset_card_of_nodup (List.nodup_dedup _)).le r


/-- **Optimal labels in the subset table.** Suppose the terminal list has no duplicates,
the site list contains every ambient vertex, and link costs are nonnegative and satisfy
the triangle inequality. For every subset of these terminals with at most `k` members
and every root, the stage-`k` label gives a plan with precisely those tips and its cost.
That cost is no larger than the cost of any plan covering the subset.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for processing
terminal subsets in increasing cardinality and computing a state for each ambient vertex. -/
theorem table_spec (d : V → V → W) (nn : ∀ a b, 0 ≤ d a b)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (sites ts : List V) (all : ∀ v, v ∈ sites)
    (nd : ts.Nodup) (k : ℕ) (S : Finset V) (sub : S ⊆ ts.toFinset) (size : S.card ≤ k) (r : V) :
    let z := readState (table d sites ts k) S r
    z.2.leaves = S ∧ z.1 = z.2.cost d r ∧ ∀ p : Plan V, S ⊆ p.leaves → z.1 ≤ p.cost d r :=
  states_best d nn tri sites ts all nd k S sub size r

omit [IsOrderedAddMonoid W] in
/-- **Subset table column count.** Through stage `k`, there is one column for each
choice of at most `k` terminal positions. For the deduplicated terminal list, those
are distinct terminal subsets. This counts columns, not machine time or lookup cost.

Source: Hougardy et al., [§2, p. 3](https://arxiv.org/pdf/1406.0492v3#page=3), for the subset
state space. -/
theorem table_length (d : V → V → W) (sites ts : List V) (k : ℕ) :
    (table d sites ts k).length = ∑ i ∈ range (k + 1), ts.length.choose i := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    simp only [table,List.length_append,List.length_map,List.length_sublistsLen,ih,sum_range_succ]
    omega

end Cslib.Algorithms.Lean.DreyfusWagner
