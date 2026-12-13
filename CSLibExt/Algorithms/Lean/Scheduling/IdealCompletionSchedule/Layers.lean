/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Scheduling.IdealCompletionSchedule.Prefix
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Dedup

/-!
# Sparse cardinality layers of precedence ideals

Extend a retained schedule only by a ready unscheduled job. Multiple ways to reach the same
completed subset compete on accumulated weighted completion time; only one winner survives
before the next extension. Infeasible subsets are never extended and missing rows are not
interpreted as zero-cost schedules.
-/

public section

namespace Cslib.Algorithms.Lean.IdealCompletionSchedule

open Finset MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

private abbrev Entry := Finset ℕ × ℕ × List ℕ
private def after (jobs : List (ℕ × ℕ)) (r : Entry) (j : ℕ) : Entry :=
  (insert j r.1,r.2.1 + (jobs.getD j (0,0)).2 * (elapsed jobs r.1 + (jobs.getD j (0,0)).1),
    r.2.2 ++ [j])
private def extend (jobs P : List (ℕ × ℕ)) (r : Entry) :=
  ((List.range jobs.length).filter fun j => decide (j ∉ r.1 ∧ Ready P r.1 j)).map (after jobs r)
private def bucket (xs : List Entry) (S : Finset ℕ) := xs.filter fun r => decide (r.1 = S)
private def winner (xs : List Entry) (S : Finset ℕ) :=
  ((bucket xs S).minOn? fun r => r.2.1).getD (S,0,[])
private def compact (xs : List Entry) := (xs.map Prod.fst).dedup.map (winner xs)

private theorem wins (xs : List Entry) (S : Finset ℕ) (key : S ∈ xs.map Prod.fst) :
    winner xs S ∈ xs ∧ (winner xs S).1 = S ∧ ∀ r ∈ xs, r.1 = S → (winner xs S).2.1 ≤ r.2.1 := by
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp key
  have m : a ∈ bucket xs S := List.mem_filter.mpr ⟨ha,decide_eq_true eq⟩
  have ne := List.ne_nil_of_mem m
  rw [winner,List.minOn?_eq_some_minOn ne]; simp only [Option.getD_some]
  have mem := List.mem_filter.mp
    (List.minOn_mem (xs := bucket xs S) (h := ne) (f := fun r => r.2.1))
  exact ⟨mem.1,of_decide_eq_true mem.2,fun r hr e =>
    List.apply_minOn_le_of_mem (f := fun r => r.2.1)
    (show r ∈ bucket xs S from List.mem_filter.mpr ⟨hr,decide_eq_true e⟩)⟩

private theorem compact_sub (xs : List Entry) : compact xs ⊆ xs := by
  intro r m; obtain ⟨S,h,rfl⟩ := List.mem_map.mp m; exact (wins xs S (List.mem_dedup.mp h)).1

private theorem retained {r : Entry} {xs} (m : r ∈ xs) :
    ∃ q ∈ compact xs, q.1 = r.1 ∧ q.2.1 ≤ r.2.1 := by
  have key := List.mem_map_of_mem (f := Prod.fst) m; have h := wins xs r.1 key
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_dedup.mpr key,rfl⟩,h.2.1,h.2.2 _ m rfl⟩

private theorem compact_keys (xs : List Entry) : ((compact xs).map Prod.fst).Nodup := by
  have eq : (compact xs).map Prod.fst = (xs.map Prod.fst).dedup := by
    rw [compact,List.map_map,List.map_congr_left (g := id) (by
      intro a m; exact (wins xs a (List.mem_dedup.mp m)).2.1),List.map_id]
  rw [eq]; exact List.nodup_dedup _

/-- **Optimal prefixes with a fixed number of completed jobs.** Each row contains
the completed subset, its best cost and one order attaining it. Grow only by ready jobs
and combine equal keys at each cardinality before extending any of them again. This helper
does not validate the arc list. Rejection of malformed endpoints is part of the full solver.

Source: Cygan et al., [§2.1–2.2, (1), pp. 3–4](https://arxiv.org/pdf/1108.0810v2#page=3),
for the classical subset recurrence with unit weights. Ready-only generation and the
weighted transition are implemented here. -/
def layer (jobs P : List (ℕ × ℕ)) : ℕ → List (Finset ℕ × ℕ × List ℕ)
  | 0 => [(∅,0,[])]
  | k+1 => compact ((layer jobs P k).flatMap (extend jobs P))

private def Sound (jobs P : List (ℕ × ℕ)) (k : ℕ) (r : Entry) :=
  Legal jobs.length P r.2.2 ∧ r.2.2.length = k ∧ r.1 = r.2.2.toFinset ∧
    r.2.1 = WeightedCompletion jobs r.2.2

private theorem sound (jobs P : List (ℕ × ℕ)) (k : ℕ) :
    ∀ r ∈ layer jobs P k, Sound jobs P k r := by
  induction k with
  | zero =>
    intro r m; obtain rfl := List.mem_singleton.mp m
    exact ⟨by simp [Legal],rfl,rfl,rfl⟩
  | succ k ih =>
    intro r m; have step := compact_sub _ m; obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp step
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    obtain ⟨range,test⟩ := List.mem_filter.mp hj
    obtain ⟨new,ready⟩ := of_decide_eq_true test
    obtain ⟨ok,len,key,price⟩ := ih q hq
    rw [key] at new ready
    refine ⟨legal_snoc.mpr ⟨ok,List.mem_range.mp range,
      fun m => new (List.mem_toFinset.mpr m),ready⟩,
      by simp [after,len],by ext t; simp [after,key],?_⟩
    simp only [after,weighted_snoc jobs _ ok.1,price,key]

private theorem covers (jobs P : List (ℕ × ℕ)) (l : List ℕ) (ok : Legal jobs.length P l) :
    ∃ r ∈ layer jobs P l.length, r.1 = l.toFinset ∧ r.2.1 ≤ WeightedCompletion jobs l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨_,.head _,rfl,le_refl _⟩
  | append_singleton l j ih =>
    obtain ⟨valid,bound,new,ready⟩ := legal_snoc.mp ok
    obtain ⟨r,m,key,le⟩ := ih valid
    have allowed : j ∉ r.1 ∧ Ready P r.1 j := by simpa [key] using And.intro new ready
    have step : after jobs r j ∈ (layer jobs P l.length).flatMap (extend jobs P) :=
      List.mem_flatMap.mpr ⟨r,m,List.mem_map.mpr ⟨j,List.mem_filter.mpr
        ⟨List.mem_range.mpr bound,decide_eq_true allowed⟩,rfl⟩⟩
    obtain ⟨q,hq,same,better⟩ := retained step
    refine ⟨q,by simpa [layer] using hq,?_,?_⟩
    · rw [same]; ext t; simp [after,key]
    · rw [weighted_snoc jobs _ valid.1]; apply better.trans; simpa [after,key] using
        Nat.add_le_add_right le
          ((jobs.getD j (0,0)).2 * (elapsed jobs l.toFinset + (jobs.getD j (0,0)).1))

/-- **One optimal witness per reachable ideal.** The keys of a layer are distinct.
Each retained row has the advertised job count, is legally schedulable, and its cost is
exactly the original weighted completion fold. Every legal prefix of that length has a
row with the same key costing no more, so no legal competitor is missed.

Source: Cygan et al., [§2.1–2.2, (1)](https://arxiv.org/pdf/1108.0810v2#page=3), for optimal
prefixes in the unweighted problem. The weighted layer invariant is proved here. -/
theorem layer_spec (jobs P : List (ℕ × ℕ)) (k : ℕ) :
    ((layer jobs P k).map Prod.fst).Nodup ∧
    (∀ r ∈ layer jobs P k, Legal jobs.length P r.2.2 ∧ r.2.2.length = k ∧
      r.1 = r.2.2.toFinset ∧ r.2.1 = WeightedCompletion jobs r.2.2) ∧
    ∀ l, Legal jobs.length P l → l.length = k → ∃ r ∈ layer jobs P k,
      r.1 = l.toFinset ∧ r.2.1 ≤ WeightedCompletion jobs l := by
  refine ⟨?_,sound jobs P k,fun l h len => len ▸ covers jobs P l h⟩
  cases k with
  | zero => simp [layer]
  | succ k => exact compact_keys _

end Cslib.Algorithms.Lean.IdealCompletionSchedule
