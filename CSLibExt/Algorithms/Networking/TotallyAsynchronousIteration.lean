/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The totally asynchronous iteration model: absolutely summable variant

`IsAbsolutelySummableAsynchronousRun` is the absolutely summable variant of Bertsekas's
continuous-time buffer model for a self-map of a set of extended-real vectors. After clipping
a coordinate to any finite real interval, its jumps over each `(s, t]` must be absolutely
summable and sum to its change. Rule (3) in Bertsekas's §2 does not impose summability, so the
variant excludes runs with write jumps that converge only conditionally after clipping.

The schedule records the start and finish of each buffer write. Immediately before Assumption A
(p. 112), Bertsekas says there are no other assumptions on the length, timing, or sequencing
of the intervals. The variant does not require sequence indexing or local finiteness. The
completion times of each buffer are unbounded, and the input times of its writes escape every
bound as the completion times tend to infinity. Neither condition bounds the duration of
individual operations. No convergence of the vector estimates is asserted.

## Relation to the convergence theorem

This variant cannot replace the run hypothesis of Bertsekas's convergence proposition in §3.
The one-node, one-coordinate run in `TotallyAsynchronousIterationRightAccumulationTests`
starts with value zero under the map $x \mapsto \min(2x, 1)$ on finite values, which fixes zero.
Its computations on $[t_{n+1}, t_n]$, where $t_n = 1 + 2^{-n}$, write $2^{-n}$ at $t_n$.
These changes have no first completion. Unit-length computations from time 2 onward satisfy
Assumption A while keeping the value at one. Taking every $X^k$ to be the singleton containing
zero satisfies Assumption B: all such sequences converge to zero, and computing, copying,
and synchronous rounds preserve zero. With this variant as the run hypothesis, the proposition
would incorrectly predict convergence to zero from the initial zero buffer.

## References

* Dimitri P. Bertsekas, *Distributed asynchronous computation of fixed points*,
  Mathematical Programming **27** (1983), 107–120, §2, pp. 110–112, equations (7)–(8),
  rule (3) and Assumption A; §3, Assumption B and the convergence proposition.
-/

public section

namespace Cslib.Algorithms.Networking.AsynchronousIteration

open scoped NNReal

variable {I : Type*} {n : ℕ}

/-- **The totally asynchronous iteration model (absolutely summable variant).** For a
self-map `f` of a set `X` of extended-real vectors indexed by `I`, the fibers of
`owner : I → Fin n` are the coordinate blocks of the `n` nodes. Blocks may be empty.
`x t j i` is node `j`'s estimate of coordinate `i` at nonnegative real time `t`; the buffer
`Bⱼₘ` at `j` consists of the coordinates owned by `m`. The set `writes j m` records pairs
`(s, t)` of input and completion times for this buffer.
Its update times are `Prod.snd '' writes j m`; `(s, t)` records a sample from time `s`, with
elapsed delay `t - s`. There is no sample time assigned at times that are not updates.

Every interval has positive length. Intervals writing the same buffer have disjoint interiors,
and a node cannot compute and transmit at the same time. Intervals can share endpoints; outgoing
transmissions to different recipients can overlap, and receives do not interrupt computing or
transmitting. Time outside a node's computations and outgoing transmissions is idle.

* A diagonal interval `(s, t) ∈ writes j j` computes from `x s j ∈ X` and at `t` replaces the
  owned coordinates by the corresponding coordinates of `f (x s j)`.
* An off-diagonal interval `(s, t) ∈ writes j m` copies the coordinates owned by `m` from
  `x s m` into `x t j`.
* A completion is value-changing for a coordinate if the values in its buffer at the start
  and end of that write differ. A coordinate holds its value across every interval `(s, t]`
  with no such completion, even if it contains no-op writes. The trace is right-continuous
  everywhere and agrees with its left limit at times without a value-changing completion
  (when there are times to the left). Thus the coordinate holds the latest changed value
  when there is a latest change, and the initial value if there has been no change.
  Completion times may accumulate from either side; the corresponding one-sided limits
  still apply. In this **absolutely summable variant**, for every pair of finite bounds
  `lo ≤ hi`, clip the coordinate to `[lo, hi]` and read the result as a real number. On each
  `(s, t]` the clipped jumps at write completions there must be absolutely summable and sum
  to the clipped change. Clipping handles infinite values without subtracting infinities.
  Bertsekas §2, rule (3) (p. 112), imposes no summability requirement. This variant therefore
  excludes runs whose accumulating clipped jumps converge only conditionally. For example,
  starting at zero, jumps $(-1)^{n+1}/(n+1)$ at $t_n = 1 - 1/(n+1)$ for $n \ge 1$ converge
  in time order, but their absolute values do not sum to a finite real even after clipping
  to $[0,1]$.
  Values at completions are the new values, including when an operation starts at that time.
  Initial buffers need not match across nodes; membership in `X` is required at computation
  starts, not at every time.
* For each sender `m` and time `a`, one window `[a, b]` with `b > a` contains a whole
  computation of `m` and a whole transmission from `m` to each other node (Assumption A).
  Thus every buffer is written at unbounded times, and the sample times of writes to each
  buffer tend to infinity with their completion times.

Source: Dimitri P. Bertsekas, *Distributed asynchronous computation of fixed points*,
Mathematical Programming **27** (1983), 107–120, §2, pp. 110–112, equations (7)–(8) and
Assumption A. This defines a run, not the existence of or convergence to a fixed point. -/
def IsAbsolutelySummableAsynchronousRun (owner : I → Fin n) (X : Set (I → EReal)) (f : X → X)
    (x : ℝ≥0 → Fin n → I → EReal) (writes : Fin n → Fin n → Set (ℝ≥0 × ℝ≥0)) : Prop :=
  (∀ j m p, p ∈ writes j m → p.1 < p.2) ∧
  (∀ j m, (writes j m).Pairwise fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1) ∧
  (∀ j m, m ≠ j → ∀ p ∈ writes j j, ∀ q ∈ writes m j, p.2 ≤ q.1 ∨ q.2 ≤ p.1) ∧
  (∀ j s t, (s, t) ∈ writes j j →
    ∃ hs : x s j ∈ X, ∀ i, owner i = j → x t j i = (f ⟨x s j, hs⟩).val i) ∧
  (∀ j m s t, j ≠ m → (s, t) ∈ writes j m → ∀ i, owner i = m → x t j i = x s m i) ∧
  (∀ j i,
    let changed := Prod.snd '' {p ∈ writes j (owner i) | x p.1 j i ≠ x p.2 j i}
    (∀ s t, s ≤ t → Disjoint (Set.Ioc s t) changed → x t j i = x s j i) ∧
    (∀ t, ContinuousWithinAt (fun u ↦ x u j i) (Set.Ici t) t) ∧
    (∀ t, t ∉ changed → ContinuousWithinAt (fun u ↦ x u j i) (Set.Iio t) t) ∧
    ∀ (lo hi : ℝ), lo ≤ hi → ∀ s t, s ≤ t →
      let read (u : ℝ≥0) := (max (lo : EReal) (min (hi : EReal) (x u j i))).toReal
      HasSum (fun p : {p // p ∈ writes j (owner i) ∧ p.2 ∈ Set.Ioc s t} ↦
        read p.val.2 - read p.val.1) (read t - read s)) ∧
  ∀ m a, ∃ b > a, ∀ j, ∃ p ∈ writes j m, a ≤ p.1 ∧ p.2 ≤ b

/-- **Run laws for the absolutely summable variant.** For a given ownership map, self-map,
buffer trace and schedule, `IsAbsolutelySummableAsynchronousRun` holds exactly when the
intervals have positive length, satisfy the per-buffer and compute/send separation rules,
and obey the computation and delivery equations at their endpoints. Each buffer coordinate
must also satisfy the holding, one-sided limit and clipped jump-sum rules, and the schedule
must satisfy the common future window in Assumption A. -/
theorem isAbsolutelySummableAsynchronousRun_iff {owner : I → Fin n} {X : Set (I → EReal)}
    {f : X → X} {x : ℝ≥0 → Fin n → I → EReal} {writes : Fin n → Fin n → Set (ℝ≥0 × ℝ≥0)} :
    IsAbsolutelySummableAsynchronousRun owner X f x writes ↔
      (∀ j m p, p ∈ writes j m → p.1 < p.2) ∧
      (∀ j m, (writes j m).Pairwise fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1) ∧
      (∀ j m, m ≠ j → ∀ p ∈ writes j j, ∀ q ∈ writes m j, p.2 ≤ q.1 ∨ q.2 ≤ p.1) ∧
      (∀ j s t, (s, t) ∈ writes j j →
        ∃ hs : x s j ∈ X, ∀ i, owner i = j → x t j i = (f ⟨x s j, hs⟩).val i) ∧
      (∀ j m s t, j ≠ m → (s, t) ∈ writes j m → ∀ i, owner i = m → x t j i = x s m i) ∧
      (∀ j i,
        let changed := Prod.snd '' {p ∈ writes j (owner i) | x p.1 j i ≠ x p.2 j i}
        (∀ s t, s ≤ t → Disjoint (Set.Ioc s t) changed → x t j i = x s j i) ∧
        (∀ t, ContinuousWithinAt (fun u ↦ x u j i) (Set.Ici t) t) ∧
        (∀ t, t ∉ changed → ContinuousWithinAt (fun u ↦ x u j i) (Set.Iio t) t) ∧
        ∀ (lo hi : ℝ), lo ≤ hi → ∀ s t, s ≤ t →
          let read (u : ℝ≥0) := (max (lo : EReal) (min (hi : EReal) (x u j i))).toReal
          HasSum (fun p : {p // p ∈ writes j (owner i) ∧ p.2 ∈ Set.Ioc s t} ↦
            read p.val.2 - read p.val.1) (read t - read s)) ∧
      ∀ m a, ∃ b > a, ∀ j, ∃ p ∈ writes j m, a ≤ p.1 ∧ p.2 ≤ b :=
  Iff.rfl

namespace IsAbsolutelySummableAsynchronousRun

variable {owner : I → Fin n} {X : Set (I → EReal)} {f : X → X}
  {x : ℝ≥0 → Fin n → I → EReal} {writes : Fin n → Fin n → Set (ℝ≥0 × ℝ≥0)}

/-- **Updates occur infinitely often.** In a run of the absolutely summable variant, each
buffer has a write completion strictly later than any given nonnegative real time. -/
theorem update_times_unbounded (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    (j m : Fin n) (a : ℝ≥0) : ∃ t ∈ Prod.snd '' writes j m, a < t := by
  obtain ⟨hpos, _, _, _, _, _, hactive⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  obtain ⟨b, _, hb⟩ := hactive m a
  obtain ⟨p, hp, hap, _⟩ := hb j
  exact ⟨p.2, ⟨p, hp, rfl⟩, hap.trans_lt (hpos j m p hp)⟩

/-- **Uniqueness of the input time of a write.** In a run of the absolutely summable variant,
if a time is a write completion for a given buffer, it determines the input time uniquely. -/
theorem existsUnique_input_time (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    {j m : Fin n} {t : ℝ≥0} (ht : t ∈ Prod.snd '' writes j m) :
    ∃! s, (s, t) ∈ writes j m := by
  obtain ⟨hpos, hsep, _, _, _, _, _⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  obtain ⟨⟨s, t'⟩, hp, rfl⟩ := ht
  refine ⟨s, hp, fun r hr ↦ ?_⟩
  by_contra hne
  have hne' : (r, t') ≠ (s, t') := fun heq ↦ hne (congrArg Prod.fst heq)
  rcases hsep j m hr hp hne' with hrs | hsr
  · exact (hpos j m (s, t') hp).not_ge hrs
  · exact (hpos j m (r, t') hr).not_ge hsr

/-- **Input times diverge with write times.** For each buffer in a run of the absolutely
summable variant and each lower bound `a`, there is a finite cutoff `b > a` such that every
write finishing at or after `b` reads at time at least `a`. This is divergence of the sampled
timestamps, not of the elapsed delays. -/
theorem input_times_eventually_ge (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    (j m : Fin n) (a : ℝ≥0) :
    ∃ b > a, ∀ p ∈ writes j m, b ≤ p.2 → a ≤ p.1 := by
  obtain ⟨hpos, hsep, _, _, _, _, hactive⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  obtain ⟨b, hab, hb⟩ := hactive m a
  obtain ⟨q, hq, haq, hqb⟩ := hb j
  refine ⟨b, hab, fun p hp hbp ↦ ?_⟩
  by_cases heq : p = q
  · exact heq ▸ haq
  · rcases hsep j m hp hq heq with hpq | hqp
    · exact ((hpos j m q hq).not_ge (hqb.trans (hbp.trans hpq))).elim
    · exact (haq.trans (hpos j m q hq).le).trans hqp

end IsAbsolutelySummableAsynchronousRun
end Cslib.Algorithms.Networking.AsynchronousIteration
