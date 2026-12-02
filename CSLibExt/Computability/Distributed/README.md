/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

# Distributed algorithms

Distributed algorithms over finite executions, alongside upstream CSLib's
`Cslib/Computability/Distributed/FLP/` (the impossibility of fault-tolerant
asynchronous consensus).

- `Byzantine/OralMessages.lean`: the oral messages algorithm `OM(m)` of Lamport,
  Shostak and Pease for the Byzantine generals problem, with fully arbitrary
  traitors. With more than `3 m` generals and at most `m` traitors, the loyal
  lieutenants decide the same value, which is the commander's value if it is
  loyal (Theorem 1, via Lemma 1).
- `Byzantine/Impossibility.lean`: the Byzantine generals problem with oral
  messages, for synchronous protocols given by per-general code over arbitrary
  state and message types. No protocol for three generals tolerates one
  traitor, in any number of rounds, by a commander version of the hexagon
  argument of Fischer, Lynch and Merritt (adapted from agreement with an input
  at every process); by simulation, no protocol for `n` generals tolerates `m`
  traitors when `3 ≤ n ≤ 3m`.
- `ChangRoberts.lean`: Chang-Roberts leader election on a unidirectional ring
  with FIFO channels. In every reachable state a leader has the strictly
  largest identifier, so there is at most one; eventual election (which needs
  a unique maximum and fairness) is not proved.
- `DynamicGraph.lean`: temporal paths in a dynamic graph given by one edge
  relation per round. If every vertex has a self-loop and, for each round `u`
  from `s` on, every vertex is reachable from a fixed root by repeating the
  relation "temporal path of `Δ` rounds starting at `u`", then from each round
  `t ≥ s` every vertex is reachable from the root by a temporal path of
  exactly `card V * Δ` rounds.
- `LamportClock.lean`: Lamport's happened-before relation on the events of an
  execution and his logical clocks. The clock algorithm satisfies the clock
  condition: if one event happened before another, its timestamp is smaller.
  Breaking ties by process gives Lamport's total order, a strict total order
  on the events that extends happened-before.
- `TwoPhaseCommit.lean`: two-phase commit as a labelled transition system, in a
  failure-free safety model. In every reachable state no process (coordinator
  or participant) has committed while another aborted, and a commit implies
  that every participant voted yes.
- `VectorClock.lean`: vector clocks over the executions of `LamportClock.lean`
  characterize happened-before: one event happened before another exactly when
  its vector timestamp is smaller in the pointwise order.

The directory indexes `CSLibExt/README.md` and `CSLibExt/Computability/README.md`
are maintained in batches by the documentation cluster of the CSLib curriculum
plan.
