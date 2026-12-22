/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.Paging
public import CSLibExt.Algorithms.Lean.Parallel.ForkJoin
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Work stealing on nested-parallel computations, and private caches

A **nested-parallel computation** (`Comp`) is a fork-join program whose unit tasks are
instructions, each accessing one memory block: it is
`Cslib.Algorithms.Lean.Parallel.ForkJoin.Prog` with a block on every task (`Comp.toProg`). Its
three cases, a single instruction, sequential composition and parallel composition, follow the
shape of the recursive definition of a series-parallel dag, with the fork and the join of a
parallel composition accessing no block; a source dag, whose fork and join nodes are
instructions too, is written here with an `instr` before and after the `par`.

**Work stealing.** Each worker holds a thread of items to run and a deque of threads that other
workers may take. Running `Comp.par x y` pushes the thread for `y` onto the bottom of the
worker's own deque, stores the work that follows the fork, and continues with `x`; the two
branches meet at a join, where the branch arriving first leaves its worker idle and the branch
arriving second carries on with the stored continuation. An idle worker takes a thread from the
bottom of its own deque, and if its deque is empty it steals one from the top of another
worker's deque, which is what `Config.steals` counts. `Comp.accesses` is the access sequence of
the uniprocess (depth-first) execution.

**Caches.** A `Cache` is a deterministic private cache: a state, an update for each access, and
the predicate telling whether an access misses; `Cache.misses` counts the misses along an access
sequence. `Cache.IsStable C` says that the same access sequence run from two cache states
differs by at most `C` misses, the property that Acar, Blelloch and Blumofe establish for caches
of `C` blocks managed by a simple (deterministic, locally decided) replacement policy.
`Cache.lru` is the least-recently-used cache of `C` blocks, one of their examples; it is the
repository's `Cslib.Algorithms.Lean.Online.Paging.lruStep` as a `Cache`, and
`Cache.misses_lru` identifies its miss count with `Paging.lruMisses`.

## References

* Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work Stealing*,
  Theory of Computing Systems 35(3):321–347, 2002, §3 (the model, work stealing, series-parallel
  computations and simple caches) and §5 (Lemma 2, Theorem 3, Lemma 11, Theorem 12).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Parallel.WorkStealing

open Cslib.Algorithms.Lean.Parallel.ForkJoin

universe u

variable {β : Type u} {P : ℕ}

/-- **A nested-parallel computation.** A fork-join program whose unit tasks are instructions:
`instr b` accesses the memory block `b`, `seq x y` runs `x` and then `y`, and `par x y` runs `x`
and `y` in parallel. The fork and the join of a `par` access no block. In the source's
series-parallel dags the fork and join nodes are instructions too; such a dag is written here
with an `instr` for each, before and after the `par`.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (series-parallel dags and
nested-parallel computations), https://doi.org/10.1007/s00224-002-1057-3; the encoding, whose
forks and joins access no block, is derived here. -/
inductive Comp (β : Type u) where
  /-- One instruction, accessing one memory block. -/
  | instr : β → Comp β
  /-- Sequential composition. -/
  | seq : Comp β → Comp β → Comp β
  /-- Parallel composition. -/
  | par : Comp β → Comp β → Comp β

/-- The fork-join program underlying a nested-parallel computation: its instructions become unit
tasks, so `Prog.work` counts the instructions and `Prog.span` the longest chain of them.

Source: derived here. -/
def Comp.toProg : Comp β → Prog
  | .instr _ => .task
  | .seq x y => .seq x.toProg y.toProg
  | .par x y => .par x.toProg y.toProg

/-- **The accesses of the uniprocess execution.** The blocks accessed, in order, by the
depth-first execution on one worker: the instructions of a composition run left to right.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (the uniprocess execution of a
work stealer), https://doi.org/10.1007/s00224-002-1057-3. -/
def Comp.accesses : Comp β → List β
  | .instr b => [b]
  | .seq x y => x.accesses ++ y.accesses
  | .par x y => x.accesses ++ y.accesses

/-- The number of instructions of a computation is the work of its fork-join program.

Source: derived here. -/
theorem Comp.length_accesses (p : Comp β) : p.accesses.length = p.toProg.work := by
  induction p with
  | instr b => rfl
  | seq x y ihx ihy => simp [Comp.accesses, Comp.toProg, Prog.work, ihx, ihy]
  | par x y ihx ihy => simp [Comp.accesses, Comp.toProg, Prog.work, ihx, ihy]

/-- **An item of a worker's thread.** Either a computation still to run, or the join of the
parallel composition that opened the thread, identified by the number the fork gave it.

Source: derived here, for the fork-join structure of Umut A. Acar, Guy E. Blelloch and Robert D.
Blumofe, *The Data Locality of Work Stealing*, Theory of Computing Systems 35(3):321–347, 2002,
§3, https://doi.org/10.1007/s00224-002-1057-3. -/
inductive Item (β : Type u) where
  /-- A computation still to run. -/
  | run : Comp β → Item β
  /-- The join of the fork with this identifier. -/
  | join : ℕ → Item β

/-- **A configuration of a work-stealing execution** on `P` workers: the thread each worker is
running (empty when it is idle), the threads in each worker's deque (the bottom first, the top
last), the work stored at each fork to be resumed after its join, the forks whose first branch
has arrived at the join, the next free fork identifier, the blocks each worker has accessed so
far in order, and the number of successful steals so far.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (the work-stealing algorithm:
deques, assigned nodes, joins and steals), https://doi.org/10.1007/s00224-002-1057-3. -/
structure Config (β : Type u) (P : ℕ) where
  /-- The thread each worker is running; `[]` for an idle worker. -/
  thread : Fin P → List (Item β)
  /-- Each worker's deque of stealable threads, bottom first. -/
  deque : Fin P → List (List (Item β))
  /-- The work stored at each fork, to be resumed by the branch that arrives at its join last. -/
  cont : ℕ → List (Item β)
  /-- The forks whose first branch has already arrived at the join. -/
  arrived : Finset ℕ
  /-- The next free fork identifier. -/
  fresh : ℕ
  /-- The blocks each worker has accessed, in order. -/
  trace : Fin P → List β
  /-- The number of successful steals so far. -/
  steals : ℕ

/-- **The initial configuration.** Worker `0` holds the whole computation, every other worker is
idle, all deques are empty, no fork has been opened and nothing has been accessed.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (an execution begins with the
root node on one process), https://doi.org/10.1007/s00224-002-1057-3. -/
def Config.start [NeZero P] (p : Comp β) : Config β P where
  thread := Function.update (fun _ => []) 0 [Item.run p]
  deque _ := []
  cont _ := []
  arrived := ∅
  fresh := 0
  trace _ := []
  steals := 0

/-- **A step of a work-stealing execution.** One worker runs an instruction, unfolds a
sequential or a parallel composition, passes a join, takes a thread from the bottom of its own
deque, or steals one from the top of another worker's deque.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (the work-stealing algorithm),
https://doi.org/10.1007/s00224-002-1057-3. -/
inductive Step : Config β P → Config β P → Prop
  /-- Running an instruction appends its block to the worker's access sequence. -/
  | instr (c : Config β P) (q : Fin P) (b : β) (rest : List (Item β))
      (h : c.thread q = Item.run (.instr b) :: rest) :
      Step c { c with thread := Function.update c.thread q rest,
                      trace := Function.update c.trace q (c.trace q ++ [b]) }
  /-- A sequential composition is unfolded in place: the worker runs the two parts in order. -/
  | seq (c : Config β P) (q : Fin P) (x y : Comp β) (rest : List (Item β))
      (h : c.thread q = Item.run (.seq x y) :: rest) :
      Step c { c with
        thread := Function.update c.thread q (Item.run x :: Item.run y :: rest) }
  /-- A parallel composition opens a fork: the worker continues with the first branch, pushes a
  thread for the second branch onto the bottom of its own deque, and stores the work that
  follows the fork for whichever branch reaches the join last. -/
  | fork (c : Config β P) (q : Fin P) (x y : Comp β) (rest : List (Item β))
      (h : c.thread q = Item.run (.par x y) :: rest) :
      Step c { c with
        thread := Function.update c.thread q [Item.run x, Item.join c.fresh],
        deque := Function.update c.deque q
          ([Item.run y, Item.join c.fresh] :: c.deque q),
        cont := Function.update c.cont c.fresh rest,
        fresh := c.fresh + 1 }
  /-- The branch that reaches a join first leaves its worker idle. -/
  | joinFirst (c : Config β P) (q : Fin P) (i : ℕ) (h : c.thread q = [Item.join i])
      (hi : i ∉ c.arrived) :
      Step c { c with thread := Function.update c.thread q [],
                      arrived := insert i c.arrived }
  /-- The branch that reaches a join second carries on with the work stored at the fork. -/
  | joinSecond (c : Config β P) (q : Fin P) (i : ℕ) (h : c.thread q = [Item.join i])
      (hi : i ∈ c.arrived) :
      Step c { c with thread := Function.update c.thread q (c.cont i) }
  /-- An idle worker takes a thread from the bottom of its own deque. -/
  | pop (c : Config β P) (q : Fin P) (th : List (Item β)) (ds : List (List (Item β)))
      (h : c.thread q = []) (hd : c.deque q = th :: ds) :
      Step c { c with thread := Function.update c.thread q th,
                      deque := Function.update c.deque q ds }
  /-- An idle worker whose deque is empty steals the thread on top of another worker's deque. -/
  | steal (c : Config β P) (thief victim : Fin P) (ds : List (List (Item β)))
      (th : List (Item β)) (hne : thief ≠ victim) (h : c.thread thief = [])
      (hempty : c.deque thief = []) (hd : c.deque victim = ds ++ [th]) :
      Step c { c with thread := Function.update c.thread thief th,
                      deque := Function.update c.deque victim ds,
                      steals := c.steals + 1 }

/-- **A finished configuration**: every worker is idle and every deque is empty.

Source: derived here. -/
def Config.Finished (c : Config β P) : Prop := ∀ q, c.thread q = [] ∧ c.deque q = []

/-- **A complete work-stealing execution** of a computation on `P` workers: a configuration
reached from the initial one in which the whole computation has run.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (an execution runs until the
final node is executed), https://doi.org/10.1007/s00224-002-1057-3. -/
def IsExecution [NeZero P] (p : Comp β) (c : Config β P) : Prop :=
  Relation.ReflTransGen Step (Config.start p) c ∧ c.Finished

/-- **A private cache.** A deterministic cache: a state, the state after an access, and whether
an access misses. The cache's capacity is not part of this structure; `Cache.IsStable` carries
it.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (the cache model: lines holding
memory blocks and a deterministic replacement policy),
https://doi.org/10.1007/s00224-002-1057-3. -/
structure Cache (β : Type u) where
  /-- The states of the cache. -/
  State : Type u
  /-- The state before anything has been accessed. -/
  start : State
  /-- The state after an access. -/
  step : State → β → State
  /-- Whether an access misses. -/
  miss : State → β → Bool

/-- **The misses along an access sequence**, counted from a given cache state.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (the number of cache misses of an
execution), https://doi.org/10.1007/s00224-002-1057-3. -/
def Cache.misses (K : Cache β) : K.State → List β → ℕ
  | _, [] => 0
  | s, b :: bs => (if K.miss s b then 1 else 0) + K.misses (K.step s b) bs

/-- **A cache of `C` blocks is stable**: running one access sequence from two states gives miss
counts that differ by at most `C`. Acar, Blelloch and Blumofe prove this for a cache of `C`
blocks managed by a *simple* replacement policy, that is, a deterministic policy that decides to
overwrite a line using only the accesses made after the last access to that line; least-recently
used and direct-mapped caches are simple.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (simple caches) and §5, Lemma 2,
https://doi.org/10.1007/s00224-002-1057-3. -/
def Cache.IsStable (K : Cache β) (C : ℕ) : Prop :=
  ∀ s t : K.State, ∀ as : List β, K.misses s as ≤ K.misses t as + C

/-- **The least-recently-used cache of `C` blocks.** Its state lists the resident blocks, most
recently accessed first, and an access to a block not resident misses. Its step is the
repository's `Cslib.Algorithms.Lean.Online.Paging.lruStep`, which brings the accessed block to
the front and keeps the first `C` blocks, evicting the least recently used one when the
capacity is exceeded.

Source: Umut A. Acar, Guy E. Blelloch and Robert D. Blumofe, *The Data Locality of Work
Stealing*, Theory of Computing Systems 35(3):321–347, 2002, §3 (least-recently used replacement
as an example of a simple policy), https://doi.org/10.1007/s00224-002-1057-3. -/
def Cache.lru (β : Type u) [DecidableEq β] (C : ℕ) : Cache β where
  State := List β
  start := []
  step := Cslib.Algorithms.Lean.Online.Paging.lruStep C
  miss s b := decide (b ∉ s)

/-- **The misses of `Cache.lru` are the misses of the repository's LRU paging policy.**

Source: derived here. -/
theorem Cache.misses_lru {β : Type u} [DecidableEq β] (C : ℕ) (s : List β) (as : List β) :
    (Cache.lru β C).misses s as = Cslib.Algorithms.Lean.Online.Paging.lruMisses C s as := by
  induction as generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change (if decide (b ∉ s) = true then 1 else 0) +
        (Cache.lru β C).misses (Cslib.Algorithms.Lean.Online.Paging.lruStep C s b) bs =
      (if b ∈ s then 0 else 1) +
        Cslib.Algorithms.Lean.Online.Paging.lruMisses C
          (Cslib.Algorithms.Lean.Online.Paging.lruStep C s b) bs
    rw [ih]
    by_cases hb : b ∈ s <;> simp [hb]

end Cslib.Algorithms.Lean.Parallel.WorkStealing
