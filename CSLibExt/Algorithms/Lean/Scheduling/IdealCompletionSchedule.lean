/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Scheduling.IdealCompletionSchedule.Layers
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Order.WellFounded

/-!
# Minimum weighted completion time with precedence constraints

Return an optimal topological job order for one nonpreemptive machine. A ready job is not
necessarily the right one to schedule next: it may delay a high-weight job whose prerequisite
has not yet been processed. The ideal dynamic program compares all ways to end a prefix,
using the original job-fold objective and carrying a witness for each attainable subset.
-/

public section

namespace Cslib.Algorithms.Lean.IdealCompletionSchedule

open Finset MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

/-- **A full precedence-respecting order of original jobs.** The list contains every
index exactly once, and both ends of each arc are compared using the original position
convention of the decision problem. This predicate does not validate the endpoints: an
absent target has position equal to the list length. The solver checks well-formedness first.

Source: Cygan et al., [§2.1, p. 3](https://arxiv.org/pdf/1108.0810v2#page=3), for the
precedence-respecting bijection; the permutation and positions here match the decision model. -/
@[expose] def Full (n : ℕ) (P : List (ℕ × ℕ)) (l : List ℕ) :=
  l.Perm (List.range n) ∧ ∀ e ∈ P, l.idxOf e.1 < l.idxOf e.2

private lemma full_legal {n P l} (h : Full n P l) : Legal n P l ∧ l.length = n :=
  ⟨⟨h.1.nodup_iff.mpr List.nodup_range,fun _ m => List.mem_range.mp (h.1.mem_iff.mp m),
      fun e m _ => h.2 e m⟩,by simpa using h.1.length_eq⟩

private lemma legal_full {n P l} (bound : ∀ e ∈ P, e.2 < n) (h : Legal n P l) (len : l.length = n) :
    Full n P l := by
  have eq : l.toFinset = range n := eq_of_subset_of_card_le
    (fun _ m => mem_range.mpr (h.2.1 _ (List.mem_toFinset.mp m))) (by
      rw [card_range,List.toFinset_card_of_nodup h.1,len])
  have all (j : ℕ) : j ∈ l ↔ j < n := by rw [← List.mem_toFinset,eq,mem_range]
  exact ⟨(List.perm_ext_iff_of_nodup h.1 List.nodup_range).mpr
    (fun j => (all j).trans List.mem_range.symm),fun e m => h.2.2 e m ((all _).mpr (bound e m))⟩

/-- **Optimal single-machine weighted completion schedule.** Given jobs as natural
processing-time/weight pairs and precedence arcs on their original indices, return the
minimum total weighted completion time with a witnessing permutation. Reject malformed
arcs and cyclic dependencies. Empty jobs with no constraints give cost zero.

Source: Cygan et al., [§2.1–2.2, (1)](https://arxiv.org/pdf/1108.0810v2#page=3), for classical
subset scheduling with unit weights. This algorithm minimizes the weighted objective; it does
not implement the paper's faster exponential-time algorithm. -/
def solve (jobs P : List (ℕ × ℕ)) : Option (ℕ × List ℕ) :=
  if ∀ e ∈ P, e.1 < jobs.length ∧ e.2 < jobs.length ∧ e.1 ≠ e.2 then
    ((layer jobs P jobs.length).minOn? fun r => r.2.1).map Prod.snd
  else none

/-- **Global optimality in the original completion-time fold.** A successful answer
is a permutation respecting every input precedence, has exactly the reported weighted
cost, and is least among all such permutations. Failure means an invalid input or no
complete precedence-respecting schedule.

Source: Cygan et al., [§2.1, (1)](https://arxiv.org/pdf/1108.0810v2#page=3), for the unweighted
subset split. The weighted bound against all feasible orders is proved here. -/
theorem solve_spec (jobs P : List (ℕ × ℕ)) : match solve jobs P with
    | none => ¬ WellFormed (jobs, P, 0) ∨ ∀ l, ¬ Full jobs.length P l
    | some (v,l) => WellFormed (jobs, P, 0) ∧ Full jobs.length P l ∧ WeightedCompletion jobs l = v ∧
        IsLeast {x | ∃ q, Full jobs.length P q ∧ WeightedCompletion jobs q = x} v := by
  obtain ⟨_,sound,covers⟩ := layer_spec jobs P jobs.length
  by_cases wf : WellFormed (jobs, P, 0)
  · change ∀ e ∈ P, e.1 < jobs.length ∧ e.2 < jobs.length ∧ e.1 ≠ e.2 at wf
    let rows := layer jobs P jobs.length
    by_cases empty : rows = []
    · simp only [solve,ite_eq_left wf,show layer jobs P jobs.length = [] from empty,
        List.minOn?_nil,Option.map_none]; right; intro q h
      obtain ⟨legal,len⟩ := full_legal h; obtain ⟨r,m,_⟩ := covers q legal len
      change r ∈ rows at m; rw [empty] at m; contradiction
    · let r := rows.minOn (fun r => r.2.1) empty
      have m : r ∈ rows := List.minOn_mem
      have ⟨legal,len,_,cost⟩ := sound _ m
      have perm := legal_full (fun e mem => (wf e mem).2.1) legal len
      have choice : (layer jobs P jobs.length).minOn? (fun r => r.2.1) = some r :=
        List.minOn?_eq_some_minOn empty
      simp only [solve,ite_eq_left wf,choice,Option.map_some]
      refine ⟨wf,perm,cost.symm,⟨_,perm,cost.symm⟩,?_⟩; rintro _ ⟨q,h,rfl⟩
      obtain ⟨ok,count⟩ := full_legal h; obtain ⟨z,mz,_,le⟩ := covers q ok count
      exact (List.apply_minOn_le_of_mem (f := fun r => r.2.1) mz).trans le
  · change ¬ (∀ e ∈ P, e.1 < jobs.length ∧ e.2 < jobs.length ∧ e.1 ≠ e.2) at wf
    simp only [solve,ite_eq_right wf]; exact Or.inl wf

/-- **Sharp decision threshold.** The original well-formed weighted-completion
instance is feasible exactly when the solver returns a cost at most the supplied bound.
Malformed instances cannot pass by exploiting the default index of a missing job.

Source: Cygan et al., [§2.1](https://arxiv.org/pdf/1108.0810v2#page=3), treat unit weights;
the threshold for the original weighted instance predicate is proved here. -/
theorem feasible_iff (i : PrecedenceWeightedCompletionInstance) :
    WellFormed i ∧ PrecedenceWeightedCompletionFeasible i ↔
      ∃ v l, solve i.1 i.2.1 = some (v,l) ∧ v ≤ i.2.2 := by
  obtain ⟨jobs,P,K⟩ := i; have spec := solve_spec jobs P
  cases found : solve jobs P with
  | none =>
    rw [found] at spec; constructor
    · rintro ⟨wf,l,perm,ok,_⟩; rcases spec with bad | no
      · exact (bad wf).elim
      · exact (no l ⟨perm,ok⟩).elim
    · rintro ⟨v,l,eq,_⟩; contradiction
  | some pair =>
    obtain ⟨v,l⟩ := pair; rw [found] at spec; obtain ⟨wf,ok,cost,minimal⟩ := spec
    constructor
    · rintro ⟨_,q,perm,pre,le⟩; exact ⟨v,l,rfl,(minimal.2 ⟨q,⟨perm,pre⟩,rfl⟩).trans le⟩
    · rintro ⟨x,q,eq,le⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨wf,_,ok.1,ok.2,cost ▸ le⟩

/-- **A directed cycle of precedence constraints.** Some job reaches itself by a
nonempty chain of original arcs, rather than merely the empty reflexive path.

Source: the job partial order in Cygan et al., [§2.1](https://arxiv.org/pdf/1108.0810v2#page=3).
The rejection criterion for an arbitrary list of arcs is proved here. -/
@[expose] def HasCycle (n : ℕ) (P : List (ℕ × ℕ)) :=
  ∃ j : Fin n, Relation.TransGen (fun a b : Fin n => (a.val,b.val) ∈ P) j j

private theorem no_cycle {n P l} (h : Full n P l) : ¬ HasCycle n P := by
  rintro ⟨j,path⟩
  have inc {x y : Fin n} (p : Relation.TransGen (fun a b : Fin n => (a.val,b.val) ∈ P) x y) :
      l.idxOf x.val < l.idxOf y.val := by
    induction p with
    | single a => exact h.2 _ a
    | tail _ a ih => exact ih.trans (h.2 _ a)
  exact (inc path).false

private theorem extend_full {n P} (bounds : ∀ e ∈ P, e.1 < n ∧ e.2 < n) (dag : ¬ HasCycle n P) :
    ∃ l, Full n P l := by
  classical
  let R (x y : Fin n) := (x.val,y.val) ∈ P
  let T := Relation.TransGen R
  let _ : IsTrans (Fin n) T := ⟨fun _ _ _ h k => h.trans k⟩
  let _ : Std.Irrefl T := ⟨fun x h => dag ⟨x,h⟩⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl T
  have finish (fuel : ℕ) (l : List ℕ) (ok : Legal n P l) (size : n = fuel + l.length) :
      ∃ q, Full n P q := by
    induction fuel generalizing l with
    | zero => exact ⟨l,legal_full (fun e m => (bounds e m).2) ok (by omega)⟩
    | succ k ih =>
      let U : Set (Fin n) := {v | v.val ∉ l}
      have rem : U.Nonempty := by
        by_contra empty
        have sub : range n ⊆ l.toFinset := by
          intro x m; by_contra absent
          have hx : x ∉ l := fun h => absent (List.mem_toFinset.mpr h)
          exact empty ⟨⟨x,mem_range.mp m⟩,hx⟩
        have sz := card_le_card sub; rw [card_range,List.toFinset_card_of_nodup ok.1] at sz; omega
      obtain ⟨v,notin,first⟩ := wf.has_min U rem
      have ready : Ready P l.toFinset v.val := by
        intro e m eq; by_contra absent
        let u : Fin n := ⟨e.1,(bounds e m).1⟩
        have arc : R u v := by change (e.1,v.val) ∈ P; simpa [← eq] using m
        exact first u (fun h => absent (List.mem_toFinset.mpr h)) (.single arc)
      apply ih (l ++ [v.val]) (legal_snoc.mpr ⟨ok,v.isLt,notin,ready⟩); simp; omega
  exact finish n [] (by simp [Legal]) (by simp)

/-- **Cyclic precedence is exactly the obstruction on well-formed input.** With all
arcs between distinct original jobs, the optimizer returns no order exactly when the arc
relation contains a directed cycle. Zero durations or weights do not affect this criterion.

Source: Cygan et al., [§2.1](https://arxiv.org/pdf/1108.0810v2#page=3), schedule a partial
order. The equivalence on arbitrary well-formed arc lists is proved here. -/
theorem none_iff_cycle {jobs P} (wf : WellFormed (jobs, P, 0)) :
    solve jobs P = none ↔ HasCycle jobs.length P := by
  constructor
  · intro no; by_contra dag; obtain ⟨l,h⟩ := extend_full (fun e m => ⟨(wf e m).1,(wf e m).2.1⟩) dag
    have spec := solve_spec jobs P; rw [no] at spec
    exact spec.elim (fun bad => bad wf) (fun f => f l h)
  · intro cyc; cases eq : solve jobs P with
    | none => rfl
    | some z => obtain ⟨t,l⟩ := z; have spec := solve_spec jobs P; rw [eq] at spec
                exact (no_cycle spec.2.1 cyc).elim

private theorem filter_legal {n P l} (ok : Legal n P l) (S : Finset ℕ)
    (closed : ∀ e ∈ P, e.2 ∈ S → e.1 ∈ S) : Legal n P (l.filter fun j => decide (j ∈ S)) := by
  induction l using List.reverseRecOn with
  | nil => exact ok
  | append_singleton l j ih =>
    obtain ⟨prefixOk,bound,new,ready⟩ := legal_snoc.mp ok
    rw [List.filter_append]; by_cases take : j ∈ S
    · simp only [List.filter_cons,List.filter_nil,decide_eq_true take,ite_true]
      apply legal_snoc.mpr; refine ⟨ih prefixOk,bound,fun m => new (List.mem_filter.mp m).1,?_⟩
      intro e m eq; exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_toFinset.mp (ready _ m eq),decide_eq_true (closed _ m (eq ▸ take))⟩)
    · simpa [take] using ih prefixOk

/-- **Exactly the downward-closed subsets are retained for a well-formed acyclic input.** A set of
original job indices occurs in the layer for its cardinality if and only if it contains
all direct predecessors of its members and no out-of-range index. The direction from an
ideal to a row uses acyclicity: a closed set containing a cycle is not schedulable.

Source: Cygan et al., [§2.2, p. 4](https://arxiv.org/pdf/1108.0810v2#page=4), restrict states
to downward-closed sets. Equality with the generated keys is proved here. -/
theorem layer_keys_iff {jobs P} (wf : WellFormed (jobs, P, 0)) (dag : ¬ HasCycle jobs.length P)
    (S : Finset ℕ) : S ∈ (layer jobs P S.card).map Prod.fst ↔
      S ⊆ range jobs.length ∧ ∀ e ∈ P, e.2 ∈ S → e.1 ∈ S := by
  obtain ⟨_,sound,covers⟩ := layer_spec jobs P S.card
  constructor
  · rintro m; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    obtain ⟨ok,_,key,_⟩ := sound r hr; rw [key]
    exact ⟨fun _ m => mem_range.mpr (ok.2.1 _ (List.mem_toFinset.mp m)),
      fun e m v => List.mem_toFinset.mpr (ok.closed m (List.mem_toFinset.mp v))⟩
  · rintro ⟨sub,closed⟩; obtain ⟨l,full⟩ := extend_full (fun e m => ⟨(wf e m).1,(wf e m).2.1⟩) dag
    let q := l.filter fun j => decide (j ∈ S)
    have valid : Legal jobs.length P q := filter_legal (full_legal full).1 S closed
    have key : q.toFinset = S := by
      ext j; simp only [q,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]; constructor
      · exact And.right
      · exact fun m => ⟨full.1.mem_iff.mpr (List.mem_range.mpr (mem_range.mp (sub m))),m⟩
    have count := List.toFinset_card_of_nodup valid.1; rw [key] at count
    obtain ⟨r,hr,eq,_⟩ := covers q valid count.symm; exact List.mem_map.mpr ⟨r,hr,eq.trans key⟩

end Cslib.Algorithms.Lean.IdealCompletionSchedule
