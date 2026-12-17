/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Moves
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange

/-!
# Exact directed deadhead connectors retaining move IDs

A connector may use any move, not just undirected travel. A shortest-distance number
alone loses the original indices needed for a mixed-graph walk certificate. Each cell
here stores a cheapest actual move list, or no path. Distinct parallel move IDs and
unreachable directions therefore need no decoding or special finite penalty.
-/

public section
namespace Cslib.Algorithms.Lean.StackerCrane

/-- **Optimal-witness specification for an optional route.** A present answer satisfies
the supplied feasibility predicate; each feasible competitor is matched by a present
answer of no greater cost. Together these include exact infeasibility detection.

Source: attaining optimum convention used here. -/
@[expose] def Best {M : Catalog} (ok : List (Id M) → Prop) (ret : Option (List (Id M))) :=
  (∀ r, ret = some r → ok r) ∧ ∀ c, ok c → ∃ r, ret = some r ∧ charge M r ≤ charge M c

/-- **Pick a cheapest present route from a finite list.** `pick M choices` is the first route of
least charge in `choices`, or `none` if `choices` is empty.

Source: Mathlib list minimum with the original move-charge function. -/
@[expose] def pick (M : Catalog) (choices : List (List (Id M))) := choices.minOn? (charge M)

/-- **A selected route occurs among the candidates and is no dearer than any of them.** Every route
returned by `pick M choices` belongs to `choices`, and for every `c ∈ choices`, `pick M choices`
returns a route of charge at most that of `c`.

Source: `List.minOn_mem` and `List.apply_minOn_le_of_mem`. -/
theorem pick_spec (M : Catalog) (choices : List (List (Id M))) :
    Best (M := M) (· ∈ choices) (pick M choices) := by
  by_cases empty : choices = []
  · subst choices; simp [Best,pick]
  · simp only [pick,List.minOn?_eq_some_minOn empty,Best,Option.some.injEq]
    exact ⟨fun r eq => eq ▸ List.minOn_mem,fun c m => ⟨_,rfl,List.apply_minOn_le_of_mem m⟩⟩

private def step (M : Catalog) (s t : ℕ) (row : Id M → Option (List (Id M))) :=
  if s = t then some [] else pick M ((List.finRange M.length).filterMap fun e =>
    if src M e = s then (row e).map (e :: ·) else none)

/-- **Bounded connector vector for a fixed destination.** For every possible last move
compute the best way to go from its head to `t` with at most `k` further traversals.
The previous vector is materialized before all relaxations; this is not enumeration of
all walks of length `k`.

Source: witness-carrying bounded-length relaxation developed here. -/
def distances (M : Catalog) (t : ℕ) : ℕ → Vector (Option (List (Id M))) M.length
  | 0 => Vector.ofFn fun e => if dst M e = t then some [] else none
  | k+1 => let prev := distances M t k
           Vector.ofFn fun e => step M (dst M e) t (fun j => prev[j.val])

private theorem step_spec {M s t k} {row : Id M → Option (List (Id M))}
    (previous : ∀ e, Best (M := M) (fun r => Walk M (dst M e) t r ∧ r.length ≤ k) (row e)) :
    Best (M := M) (fun r => Walk M s t r ∧ r.length ≤ k+1) (step M s t row) := by
  unfold step; split
  next eq => subst t; refine ⟨?_,fun _ _ => ⟨[],rfl,Nat.zero_le _⟩⟩; rintro _ h; cases h
             exact ⟨rfl,Nat.zero_le _⟩
  next ne =>
    let ls := (List.finRange M.length).filterMap (fun e =>
      if src M e = s then (row e).map (e :: ·) else none)
    have selected := pick_spec M ls
    constructor
    · intro r ret; obtain ⟨e,_,h⟩ := List.mem_filterMap.mp (selected.1 _ ret); split at h
      next eq =>
        obtain ⟨q,retQ,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ok,len⟩ := (previous e).1 _ retQ
        exact ⟨congrArg₂ List.cons eq.symm ok,Nat.succ_le_succ len⟩
      next => contradiction
    · rintro c ⟨ok,len⟩; cases c with
      | nil => exact (ne (List.cons.inj ok).1).elim
      | cons e c =>
        obtain ⟨start,rest⟩ := List.cons.inj ok
        obtain ⟨q,h,cheap⟩ := (previous e).2 c ⟨rest,Nat.le_of_succ_le_succ len⟩
        have m : e::q ∈ ls := List.mem_filterMap.mpr ⟨_,List.mem_finRange e,by simp [start,h]⟩
        obtain ⟨r,ret,le⟩ := selected.2 _ m
        exact ⟨r,ret,le.trans (Nat.add_le_add_left cheap _)⟩

private theorem distances_spec (M : Catalog) (t k) (e : Id M) :
    Best (M := M) (fun r => Walk M (dst M e) t r ∧ r.length ≤ k) (distances M t k)[e.val] := by
  induction k generalizing e with
  | zero =>
    simp only [distances,Vector.getElem_ofFn]; split
    next eq =>
      refine ⟨?_,fun _ _ => ⟨[],rfl,Nat.zero_le _⟩⟩
      rintro _ h; cases h; exact ⟨by simp [Walk,eq],le_rfl⟩
    next ne =>
      refine ⟨fun _ h => by contradiction,?_⟩; rintro c ⟨ok,len⟩
      obtain rfl : c = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
      exact (ne (List.cons.inj ok).1).elim
  | succ k ih => simp only [distances,Vector.getElem_ofFn]; exact step_spec ih

/-- **Expanded directed shortest connector between move endpoints.** Entry `(b,a)` goes
from the head of `a` to the tail of `b`. Coincident endpoints allow an empty connector.
The two move IDs need not be different.

Source: finite connector table developed here. -/
def closure (M : Catalog) : Vector (Vector (Option (List (Id M))) M.length) M.length :=
  Vector.ofFn fun b => distances M (src M b) M.length

-- Orientations and repeated-move charges refer to the actual catalog; `none` holds even when the
-- reverse direction does have a walk.
/-- **Correctness of all entries against arbitrarily long walks.** For all moves `a` and `b`, entry
`(b, a)` of `closure M` is a cheapest walk from the head of `a` to the tail of `b`, or `none` when
there is no such walk.

Source: bounded relaxation and nonnegative move-cycle deletion proved here. -/
theorem closure_spec (M : Catalog) (a b : Id M) :
    Best (M := M) (Walk M (dst M a) (src M b)) (closure M)[b.val][a.val] := by
  simp only [closure,Vector.getElem_ofFn]
  have spec := distances_spec M (src M b) M.length a
  refine ⟨fun r h => (spec.1 r h).1,?_⟩; intro c ok
  obtain ⟨q,walk,nd,le⟩ := shorten ok
  have len : q.length ≤ M.length := by simpa using nd.length_le_card
  obtain ⟨r,h,best⟩ := spec.2 _ ⟨walk,len⟩; exact ⟨r,h,best.trans le⟩

end Cslib.Algorithms.Lean.StackerCrane
