/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering
public import CSLibExt.Complexity.NPComplete.OrienteeringDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-!
# Simple waypoint paths versus original tree walks

The matrix decision predicate uses a simple path in a complete graph. An original-edge
walk may revisit a branch vertex. Shortcut its redundant occurrences, preserving the
endpoints. Conversely realize a metric path's waypoint set by an original-edge walk
within the same budget; extra vertices visited en route have nonnegative prizes.
-/

public section

namespace Cslib.Algorithms.Lean.TreeOrienteering

open Finset Cslib.Algorithms.Lean.TreeOrienteering.Tree
open MetaMathlibExt.Complexity.NPComplete.Orienteering

/-- **Simple list of intermediate waypoints.** The start and end occur only at their
prescribed positions; consecutive listed labels are charged their tree distance, not
assumed to be adjacent in the tree itself.

Source: the simple-path convention in the existing orienteering decision model, contrasted
with the distinct-prize walk formulation in Buchin et al., [§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
@[expose] def Waypoints (T : Tree) (p : ℕ → ℕ) (t cap k : ℕ) := ∃ m : List ℕ,
  (T.root :: (m ++ [t])).Nodup ∧ insert t (seen T.root m) ⊆ T.verts ∧
    T.via T.root m t ≤ cap ∧ k ≤ ∑ x ∈ insert t (seen T.root m), p x

/-- **Shortcut or expand without losing the reward threshold.** For distinct endpoints,
a simple tour through waypoints with tree-distance costs exists exactly when an original
walk of sufficient reward fits. Repetitions of branch vertices need not survive shortcutting.

Source: proved here to compare fixed-end orienteering with the original-edge walk model
of Buchin et al., [§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem waypoints_iff {T : Tree} (v : T.Valid) {p t cap k} (ne : T.root ≠ t) :
    Waypoints T p t cap k ↔
      ∃ l c, T.Route T.root l t c ∧ c ≤ cap ∧ k ≤ ∑ x ∈ seen T.root l, p x := by
  constructor
  · rintro ⟨m,_,carrier,budget,score⟩
    obtain ⟨⟨l,r,hit⟩,_⟩ := shortest_cover v (carrier (mem_insert_self ..)) _ carrier
    exact ⟨l,_,r,(need_le_via T v m t).trans budget,score.trans (sum_le_sum_of_subset_of_nonneg hit
      (fun _ _ _ => Nat.zero_le _))⟩
  · rintro ⟨l,c,r,time,reward⟩
    let m := (l.filter fun a => decide (a ≠ T.root ∧ a ≠ t)).dedup
    have sub : m.Sublist l := (List.dedup_sublist _).trans (List.filter_sublist ..)
    have src : T.root ∉ m := by simp [m]
    have dst : t ∉ m := by simp [m]
    have same : insert t (seen T.root m) = seen T.root l := by
      have last := (r.support T.root_mem).2
      ext a; by_cases x : a = T.root <;> by_cases y : a = t <;> simp_all [m,seen]
    refine ⟨m,List.nodup_cons.mpr ⟨by simp [src,ne],List.nodup_append_comm.mpr
      (List.nodup_cons.mpr ⟨dst,List.nodup_dedup _⟩)⟩,same ▸ (r.support T.root_mem).1,?_,
      same ▸ reward⟩
    exact (via_sublist T sub _ _).trans ((r.via_eq v).trans_le time)

private def pathThrough {n : ℕ} (s t : Fin n) (m : List (Fin n))
    (nd : (s::(m ++ [t])).Nodup) : (⊤ : SimpleGraph (Fin n)).Walk s t := match m with
  | [] => .cons (by simpa using (List.nodup_cons.mp nd).1) .nil
  | x::xs => .cons (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ .head _))
      (pathThrough x t xs (List.nodup_cons.mp nd).2)

private theorem path_support {n} (s t : Fin n) (m nd) :
    (pathThrough s t m nd).support = s::(m ++ [t]) := by
  induction m generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [pathThrough,SimpleGraph.Walk.support_cons,List.cons_append]; rw [ih]

private theorem path_cost {n} (s t : Fin n) (T : Tree) (m nd) :
    ((pathThrough s t m nd).darts.map fun d => T.distance d.fst d.snd).sum =
      T.via s (m.map Fin.val) t := by
  induction m generalizing s with
  | nil => simp [pathThrough,via]
  | cons x xs ih =>
    simpa [pathThrough,via] using congrArg (T.distance s x + ·) (ih x (List.nodup_cons.mp nd).2)

private theorem walk_waypoints {n} {s t : Fin n} (T : Tree) (W : (⊤ : SimpleGraph (Fin n)).Walk s t)
    (nonempty : ¬ W.Nil) : ∃ m : List (Fin n), W.support = s::(m ++ [t]) ∧
    (W.darts.map fun d => T.distance d.fst d.snd).sum = T.via s (m.map Fin.val) t := by
  induction W with
  | nil => exact (nonempty .nil).elim
  | @cons a b t e tail rec =>
    cases tail with
    | nil => exact ⟨[],rfl,by simp [via]⟩
    | cons e' w' =>
      obtain ⟨m,hs,hc⟩ := rec (by simp)
      exact ⟨b::m,congrArg (a :: ·) hs,congrArg (T.distance a b + ·) hc⟩

/-- **Decision instance on the tree travel matrix.** For labels below `n`, use the sum
of lengths of separating edges as the complete-graph travel time. Starting and ending
scores must be zero and the endpoints distinct for the existing well-formedness convention.

Source: the existing `OrienteeringInstance` representation, compared here with the original
walk model of Buchin et al., [§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
@[expose] def instanceOf (n : ℕ) (T : Tree) (p : ℕ → ℕ) (t cap k : ℕ) : OrienteeringInstance :=
  (n, (List.range n).map (fun x => (List.range n).map (T.distance x)), T.root, t,
    (List.range n).map p, cap, k)

private lemma get_map {α : Type*} (f : ℕ → α) (n i) (d : α) (lt : i < n) :
    ((List.range n).map f).getD i d = f i := by simp [List.getD_eq_getElem?_getD,lt]

private theorem mat {n T p t cap k x y} (hx : x < n) (hy : y < n) :
    travelTime (instanceOf n T p t cap k) x y = T.distance x y := by
  simp only [travelTime,instanceOf]; rw [get_map _ _ _ _ hx,get_map _ _ _ _ hy]

private theorem pts {n T p t cap k x} (hx : x < n) :
    score (instanceOf n T p t cap k) x = p x := get_map _ _ _ _ hx

private lemma tally {n} (p : ℕ → ℕ) (l : List (Fin n)) (nd : l.Nodup) :
    (l.map fun x => p x.val).sum = ∑ x ∈ (l.map Fin.val).toFinset, p x := by
  rw [List.sum_toFinset _ (nd.map Fin.val_injective),List.map_map]; rfl

private theorem fea_iff {n T p t cap k} (carrier : T.verts = range n)
    (tm : t ∈ T.verts) (ne : T.root ≠ t) :
    OrienteeringFeasible (instanceOf n T p t cap k) ↔ Waypoints T p t cap k := by
  let i := instanceOf n T p t cap k
  have inRange (x : ℕ) : x ∈ T.verts ↔ x < n := by rw [carrier,mem_range]
  let s : Fin n := ⟨T.root,(inRange _).mp T.root_mem⟩
  let z : Fin n := ⟨t,(inRange _).mp tm⟩
  have time {u v : Fin n} (W : (⊤ : SimpleGraph (Fin n)).Walk u v) :
      (W.darts.map fun d => travelTime i d.fst d.snd).sum =
        (W.darts.map fun d => T.distance d.fst d.snd).sum := by
    congr 1; apply List.map_congr_left; intro d _; exact mat d.fst.isLt d.snd.isLt
  have profit (l : List (Fin n)) (nd : l.Nodup) :
      (l.map fun a : Fin n => score i a).sum = ∑ x ∈ (l.map Fin.val).toFinset, p x := by
    rw [← tally p l nd]; congr 1; apply List.map_congr_left; intro a _; exact pts a.isLt
  change (∃ (u v : Fin n) (W : (⊤ : SimpleGraph (Fin n)).Walk u v),
    u.val = T.root ∧ v.val = t ∧ W.IsPath ∧
    (W.darts.map fun d => travelTime i d.fst d.snd).sum ≤ cap ∧
    k ≤ (W.support.map fun a : Fin n => score i a).sum) ↔ _
  constructor
  · rintro ⟨u,v,W,hu,hv,path,limit,reward⟩
    change u.val = T.root at hu; change v.val = t at hv
    change (W.darts.map fun d => travelTime i d.fst d.snd).sum ≤ cap at limit
    change k ≤ (W.support.map fun a : Fin n => score i a).sum at reward
    obtain ⟨m,hs,hc⟩ := walk_waypoints T W (by rintro h; cases h; exact ne (hu.symm.trans hv))
    rw [time W,hc,hu,hv] at limit; rw [profit W.support path.support_nodup,hs] at reward
    have nd := path.support_nodup.map Fin.val_injective; rw [hs] at nd
    have same : ((u::(m ++ [v])).map Fin.val).toFinset =
        insert t (seen T.root (m.map Fin.val)) := by
      ext x; simp [seen,hu,hv]; tauto
    refine ⟨m.map Fin.val,by simpa [hu,hv] using nd,?_,limit,same ▸ reward⟩
    rw [← same]; intro a ha; obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact (inRange _).mpr y.isLt
  · rintro ⟨m,nd,sub,limit,reward⟩
    let lift (a : {x // x ∈ m}) : Fin n := ⟨a.val,(inRange _).mp (sub (by simp [seen,a.property]))⟩
    let q := m.attach.map lift
    have vals : q.map Fin.val = m := by simp [q,List.map_map,lift,Function.comp_def]
    have eq : (s::(q ++ [z])).map Fin.val = T.root :: (m ++ [t]) := by simp [s,z,vals]
    have nd' : (s::(q ++ [z])).Nodup := List.Nodup.of_map Fin.val (eq ▸ nd)
    let W := pathThrough s z q nd'
    have hs : W.support = s::(q ++ [z]) := path_support ..
    refine ⟨s,z,W,rfl,rfl,SimpleGraph.Walk.IsPath.mk' (hs ▸ nd'),?_,?_⟩
    · rw [time,path_cost,vals]; exact limit
    · rw [profit W.support (hs ▸ nd'),hs,eq]
      have same : (T.root::(m ++ [t])).toFinset = insert t (seen T.root m) := by
        ext x; simp [seen]; tauto
      exact same ▸ reward

/-- **Sharp threshold for the existing matrix decision predicate.** On a tree with the
full finite label range, distinct endpoints and zero endpoint rewards, its distance-matrix
instance is well-formed and admits a qualifying simple path precisely when the solver
returns an original-edge tour of sufficient prize. The two walks need not be the same list.

Source: correspondence proved here for the original-edge model in Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2), using the existing matrix encoding. -/
theorem decision_iff {n T p t cap k} (v : T.Valid) (carrier : T.verts = range n)
    (tm : t ∈ T.verts) (ne : T.root ≠ t) (startZero : p T.root = 0) (endZero : p t = 0) :
    WellFormed (instanceOf n T p t cap k) ∧ (OrienteeringFeasible (instanceOf n T p t cap k) ↔
      ∃ z, solve T p t cap = some z ∧ k ≤ z.gain) := by
  have r := T.root_mem; rw [carrier,mem_range] at r tm
  have tm' : t ∈ T.verts := carrier ▸ mem_range.mpr tm
  refine ⟨?_,?_⟩
  · refine ⟨by simp [instanceOf],?_,?_,r,tm,ne,by simp [instanceOf],(pts r).trans startZero,
      (pts tm).trans endZero⟩
    · simp [instanceOf]
    · intro x hx y hy; change x < n at hx; change y < n at hy
      exact (mat hx hy).trans ((T.distance_comm x y).trans (mat hy hx).symm)
  · rw [fea_iff carrier tm' ne,waypoints_iff v ne]; constructor
    · rintro ⟨l,c,path,time,reward⟩
      obtain ⟨z,ok⟩ := (success_iff T p t cap).mpr ⟨v,tm',_,_,path,time⟩
      exact ⟨z,ok,reward.trans ((solve_spec ok).2.2.2.2.2.2 ⟨_,_,path,time,rfl⟩)⟩
    · rintro ⟨z,ok,high⟩; obtain ⟨_,_,path,budget,gain,_⟩ := solve_spec ok
      exact ⟨_,_,path,budget,gain ▸ high⟩

end Cslib.Algorithms.Lean.TreeOrienteering
