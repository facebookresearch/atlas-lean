/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.IntervalNeighborhoodMatching.Greedy
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max
import Batteries.Data.Vector.Lemmas

/-!
# A Hall certificate using only contiguous slot intervals

A left-saturating matching is impossible if some job has an empty window or if an interval
contains more whole job windows than available slots. Conversely, split any union of windows
at an uncovered interior slot: no window can cross the gap. Induction recovers the general
finite Hall inequalities from just the interval ones. The diagnostic returns an explicit
empty job or an explicit overloaded interval when the scan cannot serve everybody.
-/

public section

namespace Cslib.Algorithms.Lean.IntervalNeighborhoodMatching

open Finset BipartiteMatching

variable {a b : ℕ} (lo hi : Fin a → ℕ)

/-- **The actual window on the finite slot set.** Intersect the inclusive release and
deadline bounds with the available slots. Empty windows are allowed.

Source: Feng et al., [§2](https://arxiv.org/pdf/2609.05057v1#page=7), for ordered slot
neighborhoods. The finite truncation and unrestricted window lengths are used here. -/
@[expose] def window (b : ℕ) (i : Fin a) : Finset (Fin b) := univ.filter fun s => Eligible lo hi i s

/-- **Jobs wholly confined to an interval.** Count a job only if every eligible slot
is inside the closed interval, not merely if the window meets it.

Source: Bessière et al., [Theorem 1, PDF p. 2](https://arxiv.org/pdf/1004.2626v1#page=2), for
Hall's neighborhood condition. The interval test is derived here. -/
@[expose] def confined (l u : Fin b) : Finset (Fin a) :=
  univ.filter fun i => window lo hi b i ⊆ Icc l u

private theorem mem_win {i : Fin a} {s : Fin b} : s ∈ window lo hi b i ↔ Eligible lo hi i s := by
  simp [window]

private theorem as_edge {i : Fin a} {s : Fin b} :
    s ∈ neighbors lo hi b i ↔ s ∈ window lo hi b i := by
  simp [neighbors,window]

private theorem hull {i : Fin a} {s t g : Fin b} (hs : s ∈ window lo hi b i)
    (ht : t ∈ window lo hi b i) (left : s ≤ g) (right : g ≤ t) : g ∈ window lo hi b i :=
  (mem_win lo hi).mpr ⟨((mem_win lo hi).mp hs).1.trans left,
    (show g.val ≤ t.val from right).trans ((mem_win lo hi).mp ht).2⟩

private theorem local_hall (all : ∀ i, (window lo hi b i).Nonempty)
    (room : ∀ l u : Fin b, (confined lo hi l u).card ≤ (Icc l u).card) (S : Finset (Fin a)) :
    S.card ≤ (S.biUnion (window lo hi b)).card := by
  induction S using (measure Finset.card).wf.induction with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with e | ⟨i,hiS⟩
    · simp [e]
    let W := window lo hi b; let N := S.biUnion W
    obtain ⟨s,hs⟩ := all i; have non : N.Nonempty := ⟨s,mem_biUnion.mpr ⟨i,hiS,hs⟩⟩
    let l := N.min' non; let u := N.max' non
    have lm : l ∈ N := min'_mem _ _; have um : u ∈ N := max'_mem _ _
    have bounds : N ⊆ Icc l u := fun t ht => mem_Icc.mpr ⟨min'_le _ _ ht,le_max' _ _ ht⟩
    change S.card ≤ N.card
    by_cases fill : Icc l u ⊆ N
    · have trapped : S ⊆ confined lo hi l u := fun j hj => mem_filter.mpr
        ⟨mem_univ _,fun t ht => bounds (mem_biUnion.mpr ⟨j,hj,ht⟩)⟩
      exact (card_le_card trapped).trans ((room l u).trans (card_le_card fill))
    · obtain ⟨g,within,gap⟩ := not_subset.mp fill
      have lg : l < g := lt_of_le_of_ne (mem_Icc.mp within).1 (fun e => gap (e ▸ lm))
      have gu : g < u := lt_of_le_of_ne (mem_Icc.mp within).2 (fun e => gap (e ▸ um))
      let L := S.filter (fun j => ∃ t ∈ W j, t < g); let R := S \ L
      have leftOf {j t} (jl : j ∈ L) (tJ : t ∈ W j) : t < g := by
        obtain ⟨m,v,hv,lt⟩ := mem_filter.mp jl; by_contra! ge
        exact gap (mem_biUnion.mpr ⟨j,m,hull lo hi hv tJ lt.le ge⟩)
      have rightOf {j t} (jr : j ∈ R) (tJ : t ∈ W j) : g < t := by
        obtain ⟨m,out⟩ := mem_sdiff.mp jr
        have neq : t ≠ g := fun e => gap (mem_biUnion.mpr ⟨j,m,e ▸ tJ⟩)
        exact lt_of_not_ge fun le => out (mem_filter.mpr ⟨m,t,tJ,lt_of_le_of_ne le neq⟩)
      obtain ⟨j,jS,lj⟩ := mem_biUnion.mp lm; obtain ⟨k,kS,uk⟩ := mem_biUnion.mp um
      have jl : j ∈ L := mem_filter.mpr ⟨jS,l,lj,lg⟩
      have kr : k ∈ R := mem_sdiff.mpr ⟨kS,fun kL => (leftOf kL uk).not_gt gu⟩
      have lsub : L ⊆ S := filter_subset ..; have rsub : R ⊆ S := sdiff_subset
      have smallerL : L.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨lsub,fun e => (mem_sdiff.mp kr).2 (e ▸ kS)⟩)
      have smallerR : R.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨rsub,fun e => (mem_sdiff.mp (show j ∈ R from e ▸ jS)).2 jl⟩)
      have sub : L.biUnion W ∪ R.biUnion W ⊆ N := union_subset
        (biUnion_subset_biUnion_of_subset_left _ lsub)
        (biUnion_subset_biUnion_of_subset_left _ rsub)
      have disj : Disjoint (L.biUnion W) (R.biUnion W) := by
        apply disjoint_left.mpr; intro t h k
        obtain ⟨i,il,ti⟩ := mem_biUnion.mp h; obtain ⟨j,jr,tj⟩ := mem_biUnion.mp k
        exact (leftOf il ti).not_gt (rightOf jr tj)
      have count := card_le_card sub; rw [card_union_of_disjoint disj] at count
      have sz : R.card + L.card = S.card := card_sdiff_add_card_eq_card lsub
      have hL := ih L smallerL; have hR := ih R smallerR
      change L.card ≤ (L.biUnion W).card at hL; change R.card ≤ (R.biUnion W).card at hR
      omega

private theorem card_all_iff (b : ℕ) : (matching lo hi b).card = a ↔
    ∃ f : Fin a → Fin b, Function.Injective f ∧ ∀ i, f i ∈ window lo hi b i := by
  classical
  let M := matching lo hi b
  obtain ⟨ok,best⟩ := matching_spec lo hi b
  have left : Set.InjOn Prod.fst (M : Set (Fin a × Fin b)) := fun p hp q hq => ok.left p hp q hq
  have size : (M.image Prod.fst).card = M.card := card_image_of_injOn left
  constructor
  · intro full; have cover : M.image Prod.fst = univ :=
      eq_univ_of_card _ (by rw [size,Fintype.card_fin]; exact full)
    have mate (i : Fin a) : ∃ j, (i,j) ∈ M := by
      obtain ⟨⟨x,y⟩,mem,e⟩ := mem_image.mp (show i ∈ M.image Prod.fst from cover ▸ mem_univ _)
      exact ⟨y,e ▸ mem⟩
    choose f h using mate
    refine ⟨f,fun x y e => congrArg Prod.fst (ok.right _ (h x) _ (h y) e),?_⟩
    exact fun i => (as_edge lo hi).mp (ok.edge _ (h i))
  · rintro ⟨f,inj,edges⟩; let P := univ.image (fun i : Fin a => (i,f i))
    have assign : IsMatching (neighbors lo hi b) P := by
      refine ⟨?_,?_,?_⟩
      · intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact (as_edge lo hi).mpr (edges i)
      · rintro p hp q hq e; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; obtain ⟨j,_,rfl⟩ := mem_image.mp hq
        exact congrArg (fun t => (t,f t)) e
      · rintro p hp q hq e; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; obtain ⟨j,_,rfl⟩ := mem_image.mp hq
        exact congrArg (fun t => (t,f t)) (inj e)
    have count : P.card = a := by
      rw [card_image_of_injective _ (show Function.Injective (fun i => (i,f i)) from
        fun _ _ h => congrArg Prod.fst h),card_univ,Fintype.card_fin]
    have upper := card_le_univ (M.image Prod.fst); rw [size,Fintype.card_fin] at upper
    exact le_antisymm upper (count.symm.le.trans (best P assign))

/-- **Hall's interval criterion for serving all jobs.** A maximum matching serves
every job exactly when no job has an empty window and no closed interval contains more
whole job windows than it has slots. There is no restriction to windows of equal length.

Source: Bessière et al., [Theorem 1, PDF p. 2](https://arxiv.org/pdf/1004.2626v1#page=2), for
ordinary Hall. The reduction to intervals by splitting at gaps is proved here. -/
theorem full_iff_intervals (b : ℕ) : (matching lo hi b).card = a ↔
    (∀ i, (window lo hi b i).Nonempty) ∧
      ∀ l u : Fin b, (confined lo hi l u).card ≤ (Icc l u).card := by
  rw [card_all_iff]; constructor
  · rintro ⟨f,inj,m⟩; refine ⟨fun i => ⟨_,m i⟩,?_⟩; intro l u
    exact card_le_card_of_injOn f (fun i hi => (mem_filter.mp hi).2 (m i)) inj.injOn
  · rintro ⟨non,ok⟩; exact (all_card_le_biUnion_card_iff_existsInjective' _).mp
      (local_hall lo hi non ok)

/-- **A checkable obstruction.** Return a job with no slot if one exists; otherwise
look for an interval containing more entire job windows than slots. When neither kind
exists there is no obstruction and the greedy matching serves every job.

Source: ordinary Hall in Bessière et al.,
[Theorem 1, PDF p. 2](https://arxiv.org/pdf/1004.2626v1#page=2); the interval search is given here. -/
def obstruction? (b : ℕ) : Option (Fin a ⊕ (Fin b × Fin b)) :=
  match (List.finRange a).find? (fun i => decide (window lo hi b i = ∅)) with
  | some i => some (.inl i)
  | none => (((List.finRange b).product (List.finRange b)).find?
      (fun (l,u) => decide ((Icc l u).card < (confined lo hi l u).card))).map Sum.inr

/-- **Failure certificates are exact.** An empty-job witness has no eligible slot;
an overloaded interval contains strictly more whole windows than slots. Either witness
certifies that no complete assignment exists, while the absence of a witness means that
the greedy matching saturates all jobs.

Source: the finite Hall criterion of Bessière et al.,
[Theorem 1](https://arxiv.org/pdf/1004.2626v1#page=2); the concrete certificates are proved here. -/
theorem obstruction?_spec (b : ℕ) :
    match obstruction? lo hi b with
    | none => (matching lo hi b).card = a
    | some (.inl i) => window lo hi b i = ∅ ∧ (matching lo hi b).card < a
    | some (.inr (l,u)) =>
      (Icc l u).card < (confined lo hi l u).card ∧ (matching lo hi b).card < a := by
  have ok := (matching_spec lo hi b).1; let M := matching lo hi b
  have left : Set.InjOn Prod.fst (M : Set (Fin a × Fin b)) := fun p hp q hq => ok.left p hp q hq
  have bound := card_le_univ (M.image Prod.fst)
  rw [card_image_of_injOn left,Fintype.card_fin] at bound
  change (matching lo hi b).card ≤ a at bound
  unfold obstruction?
  cases h : (List.finRange a).find? (fun i => decide (window lo hi b i = ∅)) with
  | some i =>
    have yes := List.find?_some h
    have e : window lo hi b i = ∅ := of_decide_eq_true yes
    refine ⟨e,lt_of_le_of_ne bound (fun eq => ?_)⟩
    have non := ((full_iff_intervals lo hi b).mp eq).1 i; simp [e] at non
  | none =>
    have non (i) : (window lo hi b i).Nonempty := by
      have miss := List.find?_eq_none.mp h i (List.mem_finRange _)
      exact nonempty_iff_ne_empty.mpr (by simpa using miss)
    dsimp only; cases q : ((List.finRange b).product (List.finRange b)).find?
        (fun (l,u) => decide ((Icc l u).card < (confined lo hi l u).card)) with
    | none =>
      apply (full_iff_intervals lo hi b).mpr; refine ⟨non,?_⟩; intro l u
      have miss := List.find?_eq_none.mp q (l,u) (by simp); simpa using miss
    | some p =>
      obtain ⟨l,u⟩ := p; have yes := List.find?_some q
      have bad : (Icc l u).card < (confined lo hi l u).card := of_decide_eq_true yes
      exact ⟨bad,lt_of_le_of_ne bound (fun eq =>
        bad.not_ge (((full_iff_intervals lo hi b).mp eq).2 l u))⟩

/-- **Interval neighborhoods in an ordered bipartite graph.** A job adjacent to two
slots is adjacent to every slot between them. Empty lists and repeated entries are
allowed: only edge membership matters.

Source: Feng et al., [§2, printed p. 6](https://arxiv.org/pdf/2609.05057v1#page=7), for
consecutiveness on the ordered right side. No uniform-length assumption is used here. -/
@[expose] def IntervalNeighbors (adj : Fin a → List (Fin b)) : Prop :=
  ∀ i, ∀ x ∈ adj i, ∀ z ∈ adj i, ∀ y, x ≤ y → y ≤ z → y ∈ adj i

private def endpoints (S : Finset (Fin b)) : ℕ × ℕ :=
  if h : S.Nonempty then ((S.min' h).val,(S.max' h).val) else (b,0)

private lemma endpoints_spec (adj : Fin a → List (Fin b)) : IntervalNeighbors adj ↔
    ∀ i (s : Fin b), s ∈ adj i ↔
      (endpoints (adj i).toFinset).1 ≤ s.val ∧ s.val ≤ (endpoints (adj i).toFinset).2 := by
  constructor
  · intro cv i s; let S := (adj i).toFinset
    by_cases non : S.Nonempty
    · rw [endpoints,dite_eq_left non]; constructor
      · intro m; have sm := List.mem_toFinset.mpr m
        exact ⟨min'_le S _ sm,le_max' S _ sm⟩
      · rintro ⟨l,h⟩; exact cv i (S.min' non) (List.mem_toFinset.mp (min'_mem S non))
          (S.max' non) (List.mem_toFinset.mp (max'_mem S non)) s l h
    · have empty : (adj i).toFinset = ∅ := not_nonempty_iff_eq_empty.mp non
      rw [endpoints,dite_eq_right non]; constructor
      · intro m; have inS := List.mem_toFinset.mpr m; simp [empty] at inS
      · exact fun h => (Nat.not_le_of_lt s.isLt h.1).elim
  · intro given i x hx z hz y xy yz
    exact (given i y).mpr ⟨((given i x).mp hx).1.trans xy,
      (show y.val ≤ z.val from yz).trans ((given i z).mp hz).2⟩

/-- **Glover matching from ordinary adjacency lists.** Compute the first and last
neighbor for each job and verify that every intervening slot is actually a neighbor.
Return no result for a row with a gap, rather than silently adding edges. On success
return a maximum matching on the original lists, including when some row is empty.

Sources:
- F. Glover, *Maximum matching in a convex bipartite graph* (1967) (not read; unverified).
- Feng et al., [§2 and Lemma 3.2](https://arxiv.org/pdf/2609.05057v1#page=9), for interval
  neighborhoods and the equal-length greedy exchange. The checked conversion is given here. -/
def fromAdjacency (adj : Fin a → List (Fin b)) : Option (Finset (Fin a × Fin b)) :=
  let bounds := Vector.ofFn (fun i => endpoints (adj i).toFinset)
  let l := fun i : Fin a => bounds[i].1
  let u := fun i : Fin a => bounds[i].2
  if ∀ i s, s ∈ adj i ↔ Eligible l u i s then some (matching l u b) else none

/-- **Exactness on the supplied bipartite graph.** On success the returned set consists
of original edges and is at least as large as every matching on those edges. Rejection
certifies a noninterval neighborhood in the specified slot order.

Source: Glover (1967) (not read; unverified); Feng et al., [Lemma 3.2](https://arxiv.org/pdf/2609.05057v1#page=9),
for the exchange argument in their ordered equal-length model. Recognition is proved here. -/
theorem fromAdjacency_spec (adj : Fin a → List (Fin b)) :
    match fromAdjacency adj with
    | none => ¬ IntervalNeighbors adj
    | some M => IntervalNeighbors adj ∧ IsMatching adj M ∧
        ∀ N, IsMatching adj N → N.card ≤ M.card := by
  let B := Vector.ofFn (fun i => endpoints (adj i).toFinset)
  let l (i : Fin a) := B[i].1; let u (i : Fin a) := B[i].2
  have correct : IntervalNeighbors adj ↔ ∀ i (s : Fin b), s ∈ adj i ↔ Eligible l u i s := by
    simpa [Eligible,l,u,B] using endpoints_spec adj
  by_cases eq : ∀ i (s : Fin b), s ∈ adj i ↔ Eligible l u i s
  · rw [fromAdjacency,ite_eq_left eq]
    have edgeEq {i s} : s ∈ adj i ↔ s ∈ neighbors l u b i := by
      simpa [neighbors] using eq i s
    have transport (N : Finset (Fin a × Fin b)) :
        IsMatching adj N ↔ IsMatching (neighbors l u b) N :=
      ⟨fun h => ⟨fun p m => edgeEq.mp (h.edge p m),h.left,h.right⟩,
       fun h => ⟨fun p m => edgeEq.mpr (h.edge p m),h.left,h.right⟩⟩
    have h := matching_spec l u b
    exact ⟨correct.mpr eq,(transport _).mpr h.1,fun N hm => h.2 N ((transport _).mp hm)⟩
  · rw [fromAdjacency,ite_eq_right eq]; exact fun h => eq (correct.mp h)

end Cslib.Algorithms.Lean.IntervalNeighborhoodMatching
