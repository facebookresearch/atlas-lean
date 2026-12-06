/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.StablePaths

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
public theorem_wanted stablePaths_specification {V : Type*} [Finite V]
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
      ∀ (k : ℕ) [NeZero k], DisputeWheel I k → 2 ≤ k

end MathlibExt.GameTheory.StablePaths
