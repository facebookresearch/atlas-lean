/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Indexed
public import CSLibExt.Complexity.NPComplete.SetCoverDefs

/-!
# Ordinary set-cover budgets versus first-cover objectives

A bound on *every* first position is an ordinary set-cover constraint: the bounded
prefix is a subfamily covering everything. It is not a bound on the *sum* of first
positions. This bridge uses the existing sublist-based decision model and keeps
original indices even when two input sets have the same members.
-/

public section

namespace Cslib.Algorithms.Lean.MinSumSetCover

open MetaMathlibExt.Complexity.NPComplete.SetCover

/-- **Hit in the first `k` steps.** With unit durations an element is first covered no
later than `k` exactly when some set in the length-`k` prefix contains it. The predicate
remains false on an absent hit; a late or absent hit is not treated as time zero.

Source: the first-cover position in F. Happach and A. S. Schulz, *Approximation Algorithms and
LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1 (2020),
[§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2); the prefix equivalence is proved here. -/
theorem hit_by_iff {α ι : Type*} [DecidableEq α] (F : ι → Finset α) (x : α) (q : List ι) (k) :
    (∃ j t, firstHit F (fun _ => 1) x q = some (j,t) ∧ t ≤ k) ↔ ∃ j ∈ q.take k, x ∈ F j := by
  induction q generalizing k with
  | nil => simp [firstHit]
  | cons j q ih =>
    by_cases h : x ∈ F j
    · cases k <;> simp [firstHit,h]
    · cases k with
      | zero => simp [firstHit,h,Option.map_eq_some_iff]
      | succ k =>
        rw [firstHit,ite_eq_right h,List.take_succ_cons]
        have step : (∃ i ∈ j::q.take k, x ∈ F i) ↔ ∃ i ∈ q.take k, x ∈ F i := by simp [h]
        rw [step,← ih]; constructor
        · rintro ⟨a,t,eq,le⟩; obtain ⟨⟨b,s⟩,hit,pr⟩ := Option.map_eq_some_iff.mp eq
          exact ⟨_,_,hit,by have tm := congrArg Prod.snd pr; dsimp at tm; omega⟩
        · rintro ⟨b,s,hit,le⟩; exact ⟨b,1+s,by simp [hit],by omega⟩

/-- **Ordinary cover is the maximum-position threshold, not the sum threshold.** The
existing `SetCoverFeasible` holds iff there is a permutation of *all original list IDs*
covering every universe element by position `K`. In the forward direction extend the
selected sublist to a full permutation. In the reverse direction extract the prefix and
put its chosen entries back into input order to obtain the required sublist witness.

Source: first-position interpretation in F. Happach and A. S. Schulz, *Approximation Algorithms
and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1
(2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2); the existing decision bridge is
proved here. -/
theorem ordinary_iff (i : SetCoverInstance) :
    let ids := List.finRange i.2.1.length
    let F := fun j : Fin i.2.1.length => i.2.1[j.val].toFinset
    SetCoverFeasible i ↔ ∃ q : List (Fin i.2.1.length), q.Perm ids ∧
      ∀ x < i.1, ∃ j t, firstHit F (fun _ => 1) x q = some (j,t) ∧ t ≤ i.2.2 := by
  let ids := List.finRange i.2.1.length; let setAt := fun j : Fin i.2.1.length => i.2.1[j.val]
  let F := fun j => (setAt j).toFinset
  have orig : ids.map setAt = i.2.1 := by
    apply List.ext_getElem; · simp [ids]
    intro k _ _; simp [ids,setAt]
  constructor
  · rintro ⟨C,sub,len,covers⟩
    have sub' : C.Sublist (ids.map setAt) := by rw [orig]; exact sub
    obtain ⟨selected,s,eq⟩ := List.sublist_map_iff.mp sub'
    obtain ⟨tail,perm⟩ := s.exists_perm_append; refine ⟨selected ++ tail,perm.symm,?_⟩
    intro x hx; apply (hit_by_iff ..).mpr
    obtain ⟨S,m,h⟩ := covers x hx; rw [eq] at m; obtain ⟨j,js,rfl⟩ := List.mem_map.mp m
    refine ⟨j,?_,List.mem_toFinset.mpr h⟩
    have size : selected.length ≤ i.2.2 := by simpa [eq] using len
    rw [List.take_append, List.take_of_length_le size]; exact List.mem_append_left _ js
  · rintro ⟨q,perm,byK⟩
    obtain ⟨p,peq,sub⟩ := List.exists_perm_sublist (List.take_sublist i.2.2 q) perm
    have witness := sub.map setAt; change (p.map setAt).Sublist (ids.map setAt) at witness
    rw [orig] at witness; refine ⟨p.map setAt,witness,?_,?_⟩
    · rw [List.length_map,peq.length_eq,List.length_take]; exact min_le_left ..
    · intro x hx; obtain ⟨j,mem,hit⟩ := (hit_by_iff ..).mp (byK x hx)
      exact ⟨setAt j,List.mem_map_of_mem (peq.mem_iff.mpr mem),List.mem_toFinset.mp hit⟩

end Cslib.Algorithms.Lean.MinSumSetCover
