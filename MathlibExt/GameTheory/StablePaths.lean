/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MathlibExt.GameTheory.StrategicGame

public section

/-!
# Stable paths problems and dispute wheels

On a finite simple undirected graph with a destination, each vertex permits some simple
paths to that destination. Only the trivial path is permitted at the destination. Elsewhere,
permitted paths have positive natural-number ranks, and paths using different next hops have
unequal ranks. No route is represented by `none` and has rank zero.

A stable assignment fixes the destination's trivial path. At every other vertex its choice
must be an available route of maximal rank, or no route when none is available. An available
route is a permitted one-edge extension of a neighbour's assigned route. The lemma
`Instance.isStable_iff` states these conditions for the Nash-equilibrium encoding of stability.

In a dispute wheel, a positive number of cyclically indexed pivots have permitted spokes to
the destination and positive-length rims to their successor pivots. At each pivot the rim
followed by the next spoke is permitted and weakly preferred to the pivot's own spoke.
Simplicity implies there are at least two positions, but nonconsecutive pivots may coincide.

## References

* Timothy G. Griffin, F. Bruce Shepherd and Gordon Wilfong, "The Stable Paths Problem and
  Interdomain Routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243,
  §III (permitted paths, ranking and stability) and §V.B (dispute wheels, Figure 9).
-/

namespace MathlibExt.GameTheory.StablePaths

open SimpleGraph

/-- **Stable paths problem.** On a simple undirected graph `G` with finite vertex type `V`
and destination `d`, each vertex `u` permits a set of simple walks from `u` to `d`. The
trivial walk at `d` is permitted (and simplicity rules out all other walks at `d`). Ranks
are natural numbers on the permitted subtype, positive away from the destination, with
unequal ranks for different next hops at each nondestination vertex. The destination's
single route has no ranking choice; its rank is normalized to zero.
See Griffin, Shepherd and Wilfong, §III. -/
structure Instance {V : Type*} [Finite V] (G : SimpleGraph V) (d : V) where
  /-- The permitted walks from a vertex to the destination. -/
  permitted : ∀ u, Set (G.Walk u d)
  /-- A permitted walk does not repeat a vertex. -/
  isPath_of_mem : ∀ {u} {p : G.Walk u d}, p ∈ permitted u → p.IsPath
  /-- The destination permits its trivial walk. -/
  nil_mem : Walk.nil ∈ permitted d
  /-- The rank of a permitted path, with larger values preferred. -/
  rank : ∀ {u}, {p // p ∈ permitted u} → ℕ
  /-- Away from the destination every permitted path outranks no route. -/
  rank_pos : ∀ {u} (p : {p // p ∈ permitted u}), u ≠ d → 0 < rank p
  /-- The trivial route's rank at the destination is normalized to zero. -/
  rank_nil : rank ⟨Walk.nil, nil_mem⟩ = 0
  /-- At a nondestination vertex, paths through different next hops cannot tie. -/
  rank_ne_of_snd_ne : ∀ {u} (p q : {p // p ∈ permitted u}),
    u ≠ d → p.val.snd ≠ q.val.snd → rank p ≠ rank q

variable {V : Type*} [Finite V] {G : SimpleGraph V} {d : V}

local notation "Route(" I ", " u ")" => {p // p ∈ Instance.permitted I u}

/-- **Permitted paths at the destination.** The trivial walk is the only permitted walk
from the destination back to itself. -/
theorem Instance.mem_permitted_destination_iff (I : Instance G d) (p : G.Walk d d) :
    p ∈ I.permitted d ↔ p = Walk.nil :=
  ⟨fun hp ↦ (Walk.isPath_iff_nil.mp (I.isPath_of_mem hp)).eq_nil, fun h ↦ h ▸ I.nil_mem⟩

private def IsExtension (I : Instance G d) (π : ((u : V) → Option Route(I, u))) {u : V}
    (p : Route(I, u)) : Prop :=
  ∃ (v : V) (e : G.Adj u v) (q : Route(I, v)), π v = some q ∧ p.val = Walk.cons e q.val

open Classical in
private noncomputable def routingPayoff (I : Instance G d) (π : ((u : V) → Option Route(I, u)))
    (u : V) (s : Option Route(I, u)) : ℝ :=
  if u = d then s.elim 0 (fun _ ↦ 1)
  else s.elim 0 fun p ↦ if IsExtension I π p then I.rank p else -1

private noncomputable def routingGame (I : Instance G d) :
    StrategicGame V (fun u ↦ Option Route(I, u)) where
  payoff u π := routingPayoff I π u (π u)
  strategy_nonempty _ := ⟨none⟩

/-- **Stable path assignment.** For a stable paths problem, an assignment selects a
permitted path or `none` at each vertex. It is stable if it selects the trivial walk at the
destination and, at every other vertex, selects a permitted one-edge extension of a
neighbour's assigned path of maximal rank, or `none` when there is no such extension.
This is encoded as a pure Nash equilibrium: away from the destination, feasible routes
have their positive rank as payoff, no route has payoff zero, and an infeasible choice
has payoff minus one. At the destination the trivial route strictly beats no route.
See Griffin, Shepherd and Wilfong, §III; `Instance.isStable_iff` gives the local conditions. -/
noncomputable def Instance.IsStable (I : Instance G d) (π : (u : V) → Option Route(I, u)) : Prop :=
  @StrategicGame.IsNash _ _ (Classical.decEq V) (routingGame I) π

private theorem extension_update_iff [DecidableEq V] (I : Instance G d)
    (π : (u : V) → Option Route(I, u)) {u : V} (s : Option Route(I, u)) (p : Route(I, u)) :
    IsExtension I (Function.update π u s) p ↔ IsExtension I π p := by
  constructor <;> rintro ⟨v, e, q, hq, hp⟩
  · exact ⟨v, e, q, by simpa only [Function.update_of_ne e.ne.symm] using hq, hp⟩
  · exact ⟨v, e, q, by simpa only [Function.update_of_ne e.ne.symm] using hq, hp⟩

private theorem payoff_update [DecidableEq V] (I : Instance G d)
    (π : (u : V) → Option Route(I, u)) (u : V) (s : Option Route(I, u)) :
    routingPayoff I (Function.update π u s) u s = routingPayoff I π u s := by
  cases s with
  | none => rfl
  | some p =>
    have he := extension_update_iff I π (some p) p
    by_cases h : IsExtension I π p
    · simp [routingPayoff, h, he.mpr h]
    · simp [routingPayoff, h, he.not.mpr h]

private theorem payoff_chosen (I : Instance G d) (π : (u : V) → Option Route(I, u))
    {u : V} (hu : u ≠ d) (h : ∀ p, π u = some p → IsExtension I π p) :
    routingPayoff I π u (π u) = ((π u).elim 0 (fun p ↦ I.rank p) : ℕ) := by
  cases hp : π u with
  | none => simp [routingPayoff, hu]
  | some p => simp [routingPayoff, hu, h p hp]

/-- **Local characterization of stability.** An assignment is stable exactly when it
assigns the trivial walk at the destination and satisfies two conditions at every other
vertex: each selected route really extends a neighbour's selected route by one edge,
and every permitted extension has rank at most the selected rank (zero for `none`). -/
theorem Instance.isStable_iff (I : Instance G d) (π : (u : V) → Option Route(I, u)) :
    I.IsStable π ↔ π d = some ⟨Walk.nil, I.nil_mem⟩ ∧
      ∀ u, u ≠ d →
        (∀ p : Route(I, u), π u = some p →
          ∃ (v : V) (e : G.Adj u v) (q : Route(I, v)), π v = some q ∧ p.val = Walk.cons e q.val) ∧
        ∀ (p : Route(I, u)) (v : V) (e : G.Adj u v) (q : Route(I, v)),
          π v = some q → p.val = Walk.cons e q.val →
            I.rank p ≤ (π u).elim 0 (fun a ↦ I.rank a) := by
  classical
  unfold Instance.IsStable
  rw [StrategicGame.isNash_iff_update_le]
  change (∀ u s, routingPayoff I (Function.update π u s) u ((Function.update π u s) u) ≤
    routingPayoff I π u (π u)) ↔ _
  simp only [Function.update_self, payoff_update]
  have hd (p : Route(I, d)) : p = ⟨Walk.nil, I.nil_mem⟩ :=
    Subtype.ext ((I.mem_permitted_destination_iff p.val).mp p.property)
  constructor
  · intro h
    refine ⟨?_, fun u hu ↦ ?_⟩
    · cases hp : π d with
      | none =>
        exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)
          (by simpa [routingPayoff, hp] using h d (some ⟨Walk.nil, I.nil_mem⟩))).elim
      | some p => exact congrArg some (hd p)
    · have hExt (p : Route(I, u)) (hp : π u = some p) : IsExtension I π p := by
        by_contra hnot
        exact not_le_of_gt (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1))
          (by simpa [routingPayoff, hp, hu, hnot] using h u none)
      refine ⟨hExt, fun p v e q hq hp ↦ ?_⟩
      have hext : IsExtension I π p := ⟨v, e, q, hq, hp⟩
      have hle := h u (some p)
      rw [payoff_chosen I π hu hExt] at hle
      simpa [routingPayoff, hu, hext] using hle
  · rintro ⟨hDest, h⟩ u s
    by_cases hu : u = d
    · subst u
      cases s <;> simp [routingPayoff, hDest]
    · obtain ⟨hExt, hRank⟩ := h u hu
      rw [payoff_chosen I π hu hExt]
      cases s with
      | none => simp [routingPayoff, hu]
      | some p =>
        by_cases hext : IsExtension I π p
        · have hle : I.rank p ≤ (π u).elim 0 (fun a ↦ I.rank a) := by
            obtain ⟨v, e, q, hq, hp⟩ := hext
            exact hRank p v e q hq hp
          simpa [routingPayoff, hu, hext] using
            (Nat.cast_le.mpr hle : (_ : ℝ) ≤ _)
        · simpa [routingPayoff, hu, hext] using
            (le_trans (neg_nonpos.mpr zero_le_one) (Nat.cast_nonneg _) :
              (-1 : ℝ) ≤ ((π u).elim 0 (fun a ↦ I.rank a) : ℕ))

/-- **Dispute wheel.** A wheel of positive size `k` in a stable paths problem consists
of pivots indexed by `Fin k`, a permitted spoke from each pivot to the destination, and
a positive-length rim from each pivot to its successor (indices modulo `k`). Following
the rim and then the successor's spoke gives a permitted path at least as highly ranked
as the pivot's own spoke. There is no global distinctness requirement on the pivots.
See Griffin, Shepherd and Wilfong, §V.B, Figure 9. -/
structure DisputeWheel (I : Instance G d) (k : ℕ) [NeZero k] where
  /-- The vertex at each cyclic position. -/
  pivot : Fin k → V
  /-- The permitted spoke at each pivot. -/
  spoke : ∀ i, Route(I, pivot i)
  /-- The walk from each pivot to its cyclic successor. -/
  rim : ∀ i : Fin k, G.Walk (pivot i) (pivot (i + 1))
  /-- Each rim has at least one edge. -/
  rim_pos : ∀ i, 0 < (rim i).length
  /-- Each rim followed by the successor's spoke is permitted at the pivot. -/
  splice_mem : ∀ i, (rim i).append (spoke (i + 1)).val ∈ I.permitted (pivot i)
  /-- The splice is weakly preferred to the pivot's own spoke. -/
  rank_le : ∀ i, I.rank (spoke i) ≤ I.rank ⟨_, splice_mem i⟩

variable {I : Instance G d} {k : ℕ} [NeZero k]

/-- **Successive pivots differ.** A rim is a positive-length prefix of a simple permitted
path, so its endpoints cannot coincide. -/
theorem DisputeWheel.pivot_ne_next (W : DisputeWheel I k) (i : Fin k) :
    W.pivot i ≠ W.pivot (i + 1) := by
  intro h
  have hr : (W.rim i).IsPath := (I.isPath_of_mem (W.splice_mem i)).of_append_left
  exact (Nat.ne_of_gt (W.rim_pos i)) (hr.nil_iff_eq.mpr h).length_eq_zero

/-- **Spokes have positive length.** At any pivot the permitted splice has positive length,
so that pivot cannot be the destination and its spoke must have at least one edge. -/
theorem DisputeWheel.spoke_pos (W : DisputeWheel I k) (i : Fin k) :
    0 < (W.spoke i).val.length := by
  apply Nat.pos_of_ne_zero
  intro h
  have heq := Walk.eq_of_length_eq_zero h
  have hs := (I.isPath_of_mem (W.splice_mem i)).nil_iff_eq.mpr heq
  have hzero := hs.length_eq_zero
  rw [Walk.length_append] at hzero
  exact (Nat.ne_of_gt (W.rim_pos i)) (Nat.eq_zero_of_add_eq_zero_right hzero)

/-- **A dispute wheel has at least two positions.** Size one would make its only pivot
its own successor, contrary to simplicity of the permitted splice and positivity of the rim. -/
theorem DisputeWheel.two_le (W : DisputeWheel I k) : 2 ≤ k := by
  by_contra! hk
  have hpos := NeZero.ne k
  have heq : k = 1 := by omega
  subst k
  exact W.pivot_ne_next 0 (congrArg W.pivot (Subsingleton.elim _ _))

end MathlibExt.GameTheory.StablePaths

namespace MathlibExt.GameTheory.StablePaths

open SimpleGraph

local notation "Route(" I ", " u ")" => {p // p ∈ Instance.permitted I u}

/-- **Stable paths problems and dispute wheels.** An `Instance` supplies a finite simple
undirected graph, a destination, permitted simple paths, and natural-number ranks: `none`
has rank zero, every nondestination route has positive rank, and different next hops cannot
tie. Stability is exactly the destination's trivial route together with feasible, maximal-rank
one-edge extensions of neighbours' chosen routes, or no route when none is available.
A `DisputeWheel` supplies cyclic pivots, permitted spokes, positive-length rims and permitted
rim-spoke concatenations weakly preferred to the spokes. Such a wheel has at least two
positions; nonconsecutive pivots may coincide.

Sources: Timothy G. Griffin, F. Bruce Shepherd and Gordon Wilfong, "The Stable Paths Problem
and Interdomain Routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243,
§III and §V.B; Joan Feigenbaum, Michael Schapira and Scott Shenker, "Distributed Algorithmic
Mechanism Design", in Algorithmic Game Theory, Cambridge University Press, 2007. -/
theorem stablePaths_specification {V : Type*} [Finite V]
    (G : SimpleGraph V) (d : V) (I : Instance G d) :
    (∀ π : (u : V) → Option Route(I, u),
      I.IsStable π ↔ π d = some ⟨Walk.nil, I.nil_mem⟩ ∧
        ∀ u, u ≠ d →
          (∀ p : Route(I, u), π u = some p →
            ∃ (v : V) (e : G.Adj u v) (q : Route(I, v)),
              π v = some q ∧ p.val = Walk.cons e q.val) ∧
          ∀ (p : Route(I, u)) (v : V) (e : G.Adj u v) (q : Route(I, v)),
            π v = some q → p.val = Walk.cons e q.val →
              I.rank p ≤ (π u).elim 0 (fun a ↦ I.rank a)) ∧
      ∀ (k : ℕ) [NeZero k], DisputeWheel I k → 2 ≤ k :=
  ⟨fun π ↦ I.isStable_iff π, fun _ _ W ↦ W.two_le⟩

end MathlibExt.GameTheory.StablePaths
