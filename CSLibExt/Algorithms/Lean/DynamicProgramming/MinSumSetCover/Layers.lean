/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.FirstCover
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.Sublists

/-!
# Cardinality layers of the first-cover subset program

A state is the set of IDs already used. A row remembers an attaining order, its prefix
cost and the waiting weight at that subset. When appending a last ID, read the finished
row with that ID removed. Charge its waiting weight for the new ID's duration. Thus no
uncovered-element scan or recursive reconstruction is needed on a predecessor lookup.
-/

public section

namespace Cslib.Algorithms.Lean.MinSumSetCover

open Finset
variable {ι α A : Type*} [DecidableEq ι] [DecidableEq α] [AddCommMonoid A] [LinearOrder A]

/-- **One saved subset entry.** The set of IDs is the lookup key. The waiting weight is
shared by all extensions of this entry, independently of its chosen minimizing witness.

Source: table interface given here for the first-cover objective of F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
structure Row (ι A : Type*) where
  /-- **IDs of the completed sets.** Equal incidence sets may have different IDs.

Source: indexed ordering for F. Happach and A. S. Schulz, *Approximation Algorithms and LP
Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1 (2020),
[§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
  used : Finset ι
  /-- **Weight waiting after the prefix.** The next action charges this amount per time unit.

Source: charge interpretation here for F. Happach and A. S. Schulz, *Approximation Algorithms
and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1
(2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
  waiting : A
  /-- **Attained prefix cost.** Each waiting element pays for every step it waits through.

Source: charge interpretation here for F. Happach and A. S. Schulz, *Approximation Algorithms
and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1
(2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
  cost : A
  /-- **Attaining order of the original IDs.** The list has no repetition on a valid input.

Source: witness representation here for F. Happach and A. S. Schulz, *Approximation Algorithms
and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1
(2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
  order : List ι

private def fetch (L : List (Row ι A)) (S : Finset ι) : Row ι A :=
  (L.find? fun z => z.used == S).getD ⟨S,0,0,[]⟩

private def extend (d : ι → ℕ) (L : List (Row ι A)) (S : Finset ι) (j : ι) : A × List ι :=
  let z := fetch L (S.erase j)
  (z.cost + d j • z.waiting,z.order ++ [j])

/-- **Subset layer for one prefix length.** Store one row per length-`k` subsequence
of the input IDs. For distinct IDs these subsequences represent all size-`k` subsets in
canonical input order. Each predecessor layer is constructed once; the rows use lists
for lookup, without a constant-time access claim.

Source: exact recurrence given here for the pipelined objective described by F. Happach and A.
S. Schulz, *Approximation Algorithms and LP Relaxations for Scheduling Problems Related to
Min-Sum Set Cover*, arXiv:2001.07011v1 (2020), [§1, p.
2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
def layer (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (ids : List ι) :
    ℕ → List (Row ι A)
  | 0 => [⟨∅,residual F U w ∅,0,[]⟩]
  | k+1 =>
    let prev := layer F U w d ids k
    (ids.sublistsLen (k+1)).map fun q =>
      let S := q.toFinset
      let best := ((q.map (extend d prev S)).minOn? Prod.fst).getD (0,[])
      ⟨S,residual F U w S,best.1,best.2⟩


/-- **Number of stored rows at each cardinality.** The layer for `k` completed IDs has
exactly `ids.length.choose k` entries. This counts entries, not the time for list lookups
or for computing their residual weights.

Source: storage count proved here for the subset program for Happach and Schulz's first-cover
objective, [§1](https://arxiv.org/pdf/2001.07011v1#page=2). Reference: F. Happach and A. S.
Schulz, *Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum
Set Cover*, arXiv:2001.07011v1 (2020). -/
theorem length_layer (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (ids : List ι) (k) :
    (layer F U w d ids k).length = ids.length.choose k := by
  cases k with
  | zero => simp [layer]
  | succ k => simp [layer,List.length_sublistsLen]

omit [LinearOrder A] in
private lemma read_ok {P : Row ι A → Prop} {L : List (Row ι A)} {S : Finset ι}
    (mem : ∃ z ∈ L, z.used = S) (ok : ∀ z ∈ L, P z) :
    (fetch L S).used = S ∧ P (fetch L S) := by
  obtain ⟨r,m,e⟩ := mem
  cases found : L.find? (fun z => z.used == S) with
  | none => have miss := List.find?_eq_none.mp found r m; simp [e] at miss
  | some z =>
    have prop := List.find?_some found; simp only [fetch,found,Option.getD_some]
    exact ⟨beq_iff_eq.mp prop,ok z (List.mem_of_find?_eq_some found)⟩

private def Good (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (z : Row ι A) :=
  z.order.Nodup ∧ z.order.toFinset = z.used ∧ residual F U w z.used = z.waiting ∧
  prefixCost F U w d z.order = z.cost ∧
    ∀ q : List ι, q.Nodup → q.toFinset = z.used → z.cost ≤ prefixCost F U w d q

variable [IsOrderedAddMonoid A]

private lemma layers (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ)
    (ids : List ι) (nd : ids.Nodup) (k : ℕ) :
    (∀ z ∈ layer F U w d ids k, Good F U w d z) ∧
    ∀ S ⊆ ids.toFinset, S.card = k → ∃ z ∈ layer F U w d ids k, z.used = S := by
  induction k with
  | zero =>
    constructor
    · intro z m; obtain rfl := List.mem_singleton.mp m
      refine ⟨by simp,rfl,rfl,by simp [prefixCost,elapsed],?_⟩
      intro q _ empty; change q.toFinset = ∅ at empty
      simp only [List.toFinset_eq_empty_iff] at empty
      subst q; simp [prefixCost,elapsed]
    · intro S _ size; obtain rfl := card_eq_zero.mp size; exact ⟨_,.head _,rfl⟩
  | succ k ih =>
    let prev := layer F U w d ids k
    constructor
    · intro z m; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hq
      let S := q.toFinset; let opts := q.map (extend d prev S)
      have incl : S ⊆ ids.toFinset :=
        fun _ h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h))
      have size : S.card = k+1 := (List.toFinset_card_of_nodup (sub.nodup nd)).trans len
      have qne : q ≠ [] := by intro eq; simp [eq] at len
      have nonempty : opts ≠ [] := by simpa [opts] using qne
      let win := opts.minOn Prod.fst nonempty
      change Good F U w d ⟨S,residual F U w S,((opts.minOn? Prod.fst).getD (0,[])).1,_⟩
      rw [List.minOn?_eq_some_minOn nonempty]; change Good F U w d ⟨S,residual F U w S,win.1,win.2⟩
      have child (j : ι) (hj : j ∈ S) : (fetch prev (S.erase j)).used = S.erase j ∧
          Good F U w d (fetch prev (S.erase j)) :=
        read_ok (ih.2 (S.erase j) ((erase_subset ..).trans incl)
        (by rw [card_erase_of_mem hj,size]; omega)) ih.1
      obtain ⟨j,jq,eq⟩ := List.mem_map.mp (show win ∈ opts from List.minOn_mem)
      have js : j ∈ S := List.mem_toFinset.mpr jq
      obtain ⟨used,distinct,order,wait,cost,_⟩ := child j js
      have original := order.trans used
      have absent : j ∉ (fetch prev (S.erase j)).order := by
        intro h; have m := List.mem_toFinset.mpr h; rw [original] at m; simp at m
      refine ⟨?_,?_,rfl,?_,?_⟩
      · rw [← eq]; exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨absent,distinct⟩)
      · rw [← eq]; simp [extend,original,insert_erase js]
      · rw [← eq]; simp only [extend,prefix_snoc,cost,order,wait]
      · intro l distinct cover
        induction l using List.reverseRecOn with
        | nil => change ([] : List ι).toFinset = S at cover; rw [← cover] at size; simp at size
        | append_singleton l x _ =>
          obtain ⟨fresh,tail⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp distinct)
          have ins : insert x l.toFinset = S := by simpa using cover
          have xs : x ∈ S := ins ▸ mem_insert_self ..
          have rem : l.toFinset = S.erase x := by rw [← ins,erase_insert (by simpa using fresh)]
          obtain ⟨key,_,_,waiting,_,best⟩ := child x xs
          have budget := best l tail (rem.trans key.symm)
          have present : extend d prev S x ∈ opts := List.mem_map_of_mem (List.mem_toFinset.mp xs)
          have cmp := List.apply_minOn_le_of_mem (f := Prod.fst) present
          change win.1 ≤ prefixCost F U w d (l ++ [x]); rw [prefix_snoc,rem,← key,waiting]
          exact cmp.trans (add_le_add_left budget _)
    · intro S inc size
      let q := ids.filter (fun j => decide (j ∈ S))
      have exactSet : q.toFinset = S := by
        ext j; simp only [q,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
        exact ⟨And.right,fun m => ⟨List.mem_toFinset.mp (inc m),m⟩⟩
      have qlen := (List.toFinset_card_of_nodup (nd.filter (fun j => decide (j ∈ S)))).symm
      have present : q ∈ ids.sublistsLen (k+1) := List.mem_sublistsLen.mpr
        ⟨List.filter_sublist,qlen.trans ((congrArg Finset.card exactSet).trans size)⟩
      exact ⟨_,List.mem_map_of_mem present,exactSet⟩

/-- **Saved optimum for any prefix subset.** The specified layer contains an entry
with exactly these IDs, an attaining order, its residual weight, and a lower bound on
all orders of precisely the same subset. The prefix cost includes the elapsed waiting
of elements not yet covered, so differently ordered prefixes can safely share a state.

Source: exact subset optimality proved here for the objective of F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem layer_spec (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ)
    {ids : List ι} (nd : ids.Nodup) (S : Finset ι) (sub : S ⊆ ids.toFinset) :
    ∃ z ∈ layer F U w d ids S.card, z.used = S ∧ z.order.Nodup ∧ z.order.toFinset = S ∧
      z.waiting = residual F U w S ∧ z.cost = prefixCost F U w d z.order ∧
      ∀ q : List ι, q.Nodup → q.toFinset = S → z.cost ≤ prefixCost F U w d q := by
  obtain ⟨ok,existsRow⟩ := layers F U w d ids nd S.card
  obtain ⟨z,m,e⟩ := existsRow S sub rfl; obtain ⟨distinct,order,wait,cost,all⟩ := ok z m
  exact ⟨z,m,e,distinct,order.trans e,e ▸ wait.symm,cost.symm,
    fun q h qs => all q h (qs.trans e.symm)⟩

end Cslib.Algorithms.Lean.MinSumSetCover
