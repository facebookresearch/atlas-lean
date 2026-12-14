/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Parallel.WorkStealing
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Cache-miss upper bound for work stealing on nested-parallel computations -/

@[expose] public section

namespace WantedExt.ComputerScience.WorkStealingCacheOverheadWanted

open Cslib.Algorithms.Lean.Parallel.WorkStealing

/-- **Cache-miss upper bound for work stealing on nested-parallel computations.** Run a
nested-parallel computation on `P` workers, each with a private cache on which one access
sequence run from two states differs by at most `C` misses (`Cache.IsStable C`), which the
source's Lemma 2 gives for a simple cache of `C` blocks. If the execution performs `τ`
successful steals, the
misses summed over the workers exceed the misses of the uniprocess depth-first execution by at
most `2 C τ`:

`M_P(C) ≤ M_1(C) + 2 C τ`.

Here `M_P(C)` is the sum over workers of the misses along the worker's own access sequence from
the initial cache state, `M_1(C)` is the number of misses of the depth-first access sequence
`Comp.accesses` from the same initial state, and `τ` is `Config.steals`, the number of
successful steals of the execution. The forks and joins of `Comp` access no block, so both miss
counts count the accesses of its instructions alone.

The source's hypotheses on the machine are carried as follows. Each worker has its own cache,
which starts in `Cache.start` and sees only that worker's accesses, so no worker causes another
to miss: this is the source's race-free nested-parallel computation on a hardware-controlled
shared-memory machine with no false sharing. The cache has `C` blocks and a simple replacement
policy; `Cache.IsStable C` is what the source derives from simplicity for a cache of `C` blocks
(its Lemma 2), and the source's own examples, least-recently used and direct-mapped caches, have
it. The source's `C ≥ 1` is kept as `_hC`, which the bound does not use, and its `P ≥ 1` as the
`NeZero P` instance, which the statement does need: it gives the initial configuration a worker
to start on.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, "The Data Locality of Work
Stealing", *Theory of Computing Systems* 35(3):321-347, 2002,
https://doi.org/10.1007/s00224-002-1057-3, §5: Theorem 3 (the cache overhead is at most the
cache size times the number of drifted nodes), Lemma 11 (a series-parallel computation has at
most twice as many drifted nodes as steals) and Theorem 12 (their consequence), with Lemma 2 and
§3 for simple caches; §1 states the bound in the `2 C τ` form, where Theorem 12 as printed says
"misses" for the number of steals. -/
public theorem_wanted workStealing_misses_le {β : Type} (K : Cache β) (C P : ℕ)
    [NeZero P] (_hC : 0 < C) (hK : K.IsStable C) (p : Comp β) (c : Config β P)
    (hc : IsExecution p c) :
    ∑ q : Fin P, K.misses K.start (c.trace q) ≤ K.misses K.start p.accesses + 2 * C * c.steals

/-- **The least-recently-used cache of `C ≥ 1` blocks is stable.** Running one access sequence
from two cache states gives miss counts that differ by at most `C`. This is the source's Lemma 2
for its first example of a simple replacement policy, and it is what makes
`workStealing_misses_le` apply to least-recently-used caches. At `C = 0` it fails, since
`Cache.IsStable` compares arbitrary states: an access to a block hits from a state holding it
and misses from the empty state.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, "The Data Locality of Work
Stealing", *Theory of Computing Systems* 35(3):321-347, 2002,
https://doi.org/10.1007/s00224-002-1057-3, §3 (least-recently used replacement is simple) and
§5, Lemma 2. -/
public theorem_wanted lru_isStable {β : Type} [DecidableEq β] (C : ℕ) (hC : 0 < C) :
    (Cache.lru β C).IsStable C

end WantedExt.ComputerScience.WorkStealingCacheOverheadWanted
