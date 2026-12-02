/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Work, cache complexity, and cache obliviousness

A unit-cost RAM computation supplies the ordered word addresses read or written at each step.
RAM work counts steps, including steps with no word accesses; the ideal cache is fed the
concatenated address list. Work and misses are defined per completed execution. How to combine
inputs of one size (for example, by taking a worst case) is left to the caller.

The RAM instruction set and word representation are abstracted out, but the ordered accesses
and unit steps are part of the execution, not independently assigned cost annotations.

## References

* Matteo Frigo, Charles E. Leiserson, Harald Prokop, and Sridhar Ramachandran,
  *Cache-Oblivious Algorithms*, ACM Transactions on Algorithms 8(1), Article 4 (2012),
  §1, pp. 4:2–4:3, Fig. 1 and assumption (1); first published in FOCS 1999, pp. 285–297.
* Harald Prokop, *Cache-Oblivious Algorithms*, S.M. thesis, MIT, 1999, §1, pp. 9–12,
  Fig. 1-1 and assumption (1.1).
-/

public section

namespace Cslib.Algorithms.Lean.IdealCache

open Asymptotics Filter OfflineCaching
open scoped Asymptotics

variable {Input State Index : Type*}

/-- **RAM execution with word accesses.** `initial` loads an input into an initial state.
A step either stops (`none`) or takes one unit of RAM work, returns the addresses of all data
words read or written in that step, in order, and gives a successor state. The address list
may be empty. The type does not specify any particular RAM instruction set or restrict the
state space. -/
structure TracedRAM (Input State : Type*) where
  /-- Initial state for an input (before any steps being measured). -/
  initial : Input → State
  /-- A unit-cost step with its word accesses, or `none` when no step is taken. -/
  step : State → Option (List ℕ × State)

/-- **Cache-aware and cache-oblivious algorithms.** An oblivious algorithm supplies one RAM
machine without access to the ideal-cache configuration. An aware algorithm may choose its
RAM initialization and steps using the cache size and line length, modelling parameters that
can be tuned at compile time or runtime. No optimality of the tuning is assumed. Hardware
parameters are not part of the problem input. The distinction is about which parameters the
algorithm is given, not an equality test on the resulting access traces or miss counts.

Source: Matteo Frigo, Charles E. Leiserson, Harald Prokop, and Sridhar Ramachandran,
*Cache-Oblivious Algorithms*, ACM Transactions on Algorithms 8(1), Article 4 (2012),
§1, pp. 4:2–4:3. -/
inductive CacheAlgorithm (Input State : Type*) where
  | oblivious (ram : TracedRAM Input State)
  | aware (tune : Config → TracedRAM Input State)

private def CacheAlgorithm.machine (algorithm : CacheAlgorithm Input State) (C : Config) :
    TracedRAM Input State :=
  match algorithm with
  | .oblivious ram => ram
  | .aware tune => tune C

private def traceFrom (step : State → Option (List ℕ × State)) :
    ℕ → State → Option (List (List ℕ))
  | 0, s => if (step s).isNone then some [] else none
  | fuel + 1, s =>
    match step s with
    | none => some []
    | some (accesses, t) => List.cons accesses <$> traceFrom step fuel t

/-- **Completed RAM step trace.** On input `x`, execute the algorithm for at most `fuel`
unit-cost steps. If it halts within this bound, return the list of each step's word accesses,
including empty lists for steps with no accesses. Otherwise return `none`, not the cost of a
truncated run. A halted initial state returns the empty trace even at bound zero. -/
def CacheAlgorithm.trace (algorithm : CacheAlgorithm Input State) (C : Config) (x : Input)
    (fuel : ℕ) : Option (List (List ℕ)) :=
  let ram := algorithm.machine C
  traceFrom ram.step fuel (ram.initial x)

/-- **A traced RAM stops or takes its first step.** For an oblivious algorithm, at budget
`fuel+1`, the trace is empty if the starting state is halted. Otherwise its first list is the
addresses observed in the first step, followed by the completed trace from the successor at
budget `fuel`, if any. For the continuation only the initial state is replaced. -/
theorem CacheAlgorithm.trace_oblivious_succ (ram : TracedRAM Input State) (C : Config)
    (x : Input) (fuel : ℕ) :
    (oblivious ram).trace C x (fuel + 1) =
      match ram.step (ram.initial x) with
      | none => some []
      | some (accesses, t) =>
        List.cons accesses <$> (oblivious { ram with initial := fun _ => t }).trace C x fuel := by
  simp only [trace, machine, traceFrom]
  rfl

/-- **A zero-step trace.** At bound zero the untuned machine supplies an empty trace exactly
when the initial state is halted, and otherwise supplies no completed trace. -/
theorem CacheAlgorithm.trace_oblivious_zero (ram : TracedRAM Input State) (C : Config)
    (x : Input) : (oblivious ram).trace C x 0 =
      if (ram.step (ram.initial x)).isNone then some [] else none := by
  simp only [trace, machine, traceFrom]
  rfl

/-- **Tracing a cache-aware execution.** Fixing a configuration in a cache-aware family
selects a RAM machine. At that configuration and every step bound, its trace is the trace of
that machine used as a fixed program. -/
theorem CacheAlgorithm.trace_aware (tune : Config → TracedRAM Input State) (C : Config)
    (x : Input) (fuel : ℕ) :
    (aware tune).trace C x fuel = (oblivious (tune C)).trace C x fuel := by
  simp only [trace, machine]

/-- **Oblivious traces are configuration-independent.** For the same input and step bound,
the entire list of per-step addresses (and hence its ordered concatenation) for an oblivious
algorithm is independent of the cache configuration, including the case of no completed trace. -/
theorem CacheAlgorithm.trace_oblivious (ram : TracedRAM Input State) (C D : Config)
    (x : Input) (fuel : ℕ) : (oblivious ram).trace C x fuel = (oblivious ram).trace D x fuel := by
  induction fuel generalizing ram with
  | zero => rw [trace_oblivious_zero, trace_oblivious_zero]
  | succ fuel ih =>
    rw [trace_oblivious_succ, trace_oblivious_succ]
    split
    · rfl
    · rw [ih]

/-- **Work and cache complexity of a completed execution.** Given a cache configuration and
an execution trace grouped by unit-cost RAM step, the first component is the number of steps
and the second is `Config.cacheMisses` on their concatenated word addresses in execution order.
The cache starts empty. A step with no addresses still contributes one to work, but it makes no
cache request. A completed trace for a particular input gives the two costs on that input; the
same trace can have different miss counts on different configurations.

Source: Frigo, Leiserson, Prokop, and Ramachandran, *Cache-Oblivious Algorithms*, §1, p. 4:2. -/
def Config.executionCosts (C : Config) (steps : List (List ℕ)) : ℕ × ℕ :=
  (steps.length, C.cacheMisses steps.flatten)

/-- **Costs with two word accesses.** For any completed trace with exactly two accesses, the
first access always misses. The second is a hit if and only if the words belong to the same
cache line. Work is the number of steps, not necessarily two. -/
theorem Config.executionCosts_two (C : Config) (steps : List (List ℕ)) (a b : ℕ)
    (h : steps.flatten = [a, b]) :
    C.executionCosts steps =
      (steps.length, if a / C.lineWords = b / C.lineWords then 1 else 2) := by
  have hcap : 0 < C.lineCapacity := Nat.div_pos_iff.2
    ⟨C.lineWords_pos, C.lineWords_le_cacheWords⟩
  unfold executionCosts cacheMisses Config.run lineRequests
  rw [h]
  change (steps.length, misses (furthestInFuture C.lineCapacity [C.lineOf a, C.lineOf b] []).1) = _
  rw [(furthestInFuture_cons _ _ _ [] (by simp) (by simp)).2.2.1 (by simp) hcap]
  have ht := furthestInFuture_cons C.lineCapacity (C.lineOf b) [] [C.lineOf a]
    (by simp) (by simpa using (Nat.succ_le_iff.mpr hcap))
  by_cases heq : C.lineOf a = C.lineOf b
  · rw [ht.1 (by simp [heq]), furthestInFuture_nil]
    have heq' : a / C.lineWords = b / C.lineWords := heq
    simp [misses, heq', List.countP_cons]
  · have hn : C.lineOf b ∉ [C.lineOf a] := by simpa [eq_comm] using heq
    change a / C.lineWords ≠ b / C.lineWords at heq
    rcases Nat.eq_or_lt_of_le hcap with hsingle | hmore
    · rw [ht.2.2.2 hn hcap (by simpa using hsingle) (C.lineOf a) rfl]
      simp [furthestInFuture_nil, misses, heq, List.countP_cons]
    · rw [ht.2.2.1 hn (by simpa using hmore)]
      simp [furthestInFuture_nil, misses, heq, List.countP_cons]

/-- **Tall cache.** For a family of ideal-cache configurations and a limiting filter,
the cache is tall when squared line length is big-O of cache size, both measured in words.
Equivalently some positive real constant times squared line length is at most the cache size
eventually in that filter. It is a growth condition, not a fixed inequality with constant one.

Source: Frigo, Leiserson, Prokop, and Ramachandran, *Cache-Oblivious Algorithms*, §1,
assumption (1), p. 4:2. -/
def TallCache (l : Filter Index) (configs : Index → Config) : Prop :=
  (fun i => ((configs i).lineWords : ℝ) ^ 2) =O[l] fun i => ((configs i).cacheWords : ℝ)

/-- **Tall cache in terms of a lower bound.** A family of ideal caches is tall along `l`
exactly when some positive multiple of squared line length is eventually bounded above by
the cache size. The multiplier is independent of the family index. -/
theorem tallCache_iff (l : Filter Index) (configs : Index → Config) : TallCache l configs ↔
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * ((configs i).lineWords : ℝ) ^ 2 ≤ (configs i).cacheWords := by
  simp [TallCache, isBigO_iff'', Real.norm_eq_abs, abs_pow]

end Cslib.Algorithms.Lean.IdealCache
