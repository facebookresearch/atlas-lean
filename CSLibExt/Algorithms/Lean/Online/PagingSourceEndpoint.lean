/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.PagingMissAPI

/-!
# Paging source endpoint: offline optimum, LRU, FIFO and the deterministic lower bound

The source clauses of competitive paging with a cache of `k` pages, stated against one miss
count: the number of misses (`misses`) of a trace of the cache system `cacheLTS k`, whose
served requests are read off with `CacheEvent.request`. A legal cache lists distinct pages, at
most `k` of them.

* `offline_optimum`: from a legal initial cache, the furthest-in-future manager emits a legal
  trace serving exactly the requests, and no legal trace from the same cache serving the same
  requests misses less. This holds for every capacity, including `0`.
* `lru_competitive`: for `k ≥ 1`, the trace of LRU started from any legal cache is legal, serves
  exactly the requests and misses at most `k * OPT + k` times, where `OPT` counts the misses of
  the optimum started from any legal cache, independent of LRU's.
* `fifo_competitive`: the same bound for FIFO, through a legal trace with FIFO's miss count.
* `deterministic_lower_bound`: for `k ≥ 1` on the `k + 1` pages `Fin (k + 1)`, a deterministic
  online pager started in any state cannot satisfy `d * A ≤ c * OPT + b` on every request
  sequence when `c < k * d`, where `OPT` starts from the empty cache;
  `legal_lower_bound` counts the misses of a pager with legal steps on its trace.
* `capacity_one`: with a cache of one page, LRU, FIFO and the optimum started from the same
  cache miss equally often.

The tests show that the additive `k` is attained when the initial caches differ, that the
bounds fail at `k = 0`, and that the ratio condition `c < k * d` cannot be weakened to
`c ≤ k * d`.

Sources: Sleator and Tarjan, *Amortized efficiency of list update and paging rules*,
Communications of the ACM 28(2), 1985, Section 4: the longest-forward-distance rule (MIN)
minimizes the number of faults; Theorem 6 with equal fast-memory sizes `k` reads
`F_LRU ≤ k F_MIN + k`, its additive term reflecting different initial fast-memory contents, and
the same argument proves it for FIFO; Theorem 5 with equal sizes gives the ratio `k` against
every online algorithm, here in the asymptotic form. Borodin and El-Yaniv, *Online Computation
and Competitive Analysis*, Cambridge University Press, 1998, Chapter 3, Sections 3.3 and 3.4.

## Cost model

The cost is the number of misses; there is no computation to charge.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.PagingSourceEndpoint

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.PagingMissAPI

/-- **The offline optimum.** Let $k$ be a capacity and $c_0$ a legal cache: distinct pages, at
most $k$ of them. For every request sequence $\sigma$, the events of the furthest-in-future
manager with capacity $k$ serving $\sigma$ from $c_0$ form a legal trace of the cache system
with capacity $k$ that serves exactly $\sigma$, and every legal trace with capacity $k$ from
$c_0$ that serves exactly $\sigma$ has at least as many misses. -/
theorem offline_optimum {α : Type*} [DecidableEq α] (k : ℕ) {c₀ : List α} (hnd : c₀.Nodup)
    (hck : c₀.length ≤ k) (σ : List α) :
    (cacheLTS k).MTr c₀ (furthestInFuture k σ c₀).1 (furthestInFuture k σ c₀).2 ∧
      (furthestInFuture k σ c₀).1.map CacheEvent.request = σ ∧
      ∀ (events : List (CacheEvent α)) (cf : List α), (cacheLTS k).MTr c₀ events cf →
        events.map CacheEvent.request = σ →
          misses (furthestInFuture k σ c₀).1 ≤ misses events := by
  obtain ⟨hleg, -, -⟩ := furthestInFuture_legal k σ c₀ hnd hck
  refine ⟨hleg, furthestInFuture_requests k σ c₀ hnd hck, ?_⟩
  intro events cf htr hmap
  exact furthestInFuture_misses_le k σ c₀ hnd hck events cf htr hmap

/-- **LRU is $k$-competitive against the offline optimum.** Let $k \ge 1$, and let $c$ and $c_0$
be legal caches with capacity $k$, chosen independently. For every request sequence $\sigma$,
the trace that LRU with capacity $k$ emits when serving $\sigma$ from $c$ is a legal trace of
the cache system with capacity $k$ that serves exactly $\sigma$, and its number of misses is at
most $k m + k$, where $m$ is the number of misses of the furthest-in-future manager with
capacity $k$ serving $\sigma$ from $c_0$. -/
theorem lru_competitive {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {c c₀ : List α}
    (hc : c.Nodup) (hck : c.length ≤ k) (hnd : c₀.Nodup) (hck₀ : c₀.length ≤ k)
    (σ : List α) :
    (cacheLTS k).MTr c (lruTrace k c σ) (lruCache k c σ) ∧
      (lruTrace k c σ).map CacheEvent.request = σ ∧
      misses (lruTrace k c σ) ≤ k * misses (furthestInFuture k σ c₀).1 + k := by
  obtain ⟨hleg, hmap, -⟩ := lruTrace_spec c σ hc hck
  exact ⟨hleg, hmap, lruMisses_le_furthestInFuture hk hc hck σ hnd hck₀⟩

/-- **FIFO is $k$-competitive against the offline optimum.** Let $k \ge 1$, and let $c$ and
$c_0$ be legal caches with capacity $k$, chosen independently. For every request sequence
$\sigma$ there is a legal trace of the cache system with capacity $k$ from $c$ to the cache that
FIFO with capacity $k$ reaches from $c$ on $\sigma$; it serves exactly $\sigma$, it has as many
misses as FIFO serving $\sigma$ from $c$, and that number is at most $k m + k$, where $m$ is the
number of misses of the furthest-in-future manager with capacity $k$ serving $\sigma$ from
$c_0$. -/
theorem fifo_competitive {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {c c₀ : List α}
    (hc : c.Nodup) (hck : c.length ≤ k) (hnd : c₀.Nodup) (hck₀ : c₀.length ≤ k)
    (σ : List α) :
    ∃ events : List (CacheEvent α),
      (cacheLTS k).MTr c events (σ.foldl (fifoStep k) c) ∧
      events.map CacheEvent.request = σ ∧
      misses events = policyMisses (fifoStep k) c σ ∧
      misses events ≤ k * misses (furthestInFuture k σ c₀).1 + k := by
  obtain ⟨events, hleg, hmap, hmiss⟩ := exists_trace_fifoStep hck σ
  refine ⟨events, hleg, hmap, hmiss, ?_⟩
  rw [hmiss]
  have h := fifoMisses_le_furthestInFuture hk (⟨c, hc, hck⟩ : (fifoPager α k).State) σ hnd hck₀
  have h2 := fifoPager_misses (⟨c, hc, hck⟩ : (fifoPager α k).State) σ
  rw [h2] at h
  exact h

private abbrev restartPager {k : ℕ} (A : OnlinePager (Fin (k + 1)) k)
    (q : A.State) : OnlinePager (Fin (k + 1)) k where
  State := A.State
  init := q
  cache := A.cache
  step := A.step
  cache_le := A.cache_le

private theorem restartPager_misses {k : ℕ} (A : OnlinePager (Fin (k + 1)) k)
    (q : A.State) (q' : (restartPager A q).State) (σ : List (Fin (k + 1))) :
    (restartPager A q).misses q' σ = A.misses q' σ := by
  induction σ generalizing q' with
  | nil => rfl
  | cons p σ ih => simp only [OnlinePager.misses, ih]

private theorem nodup_of_length_le_one {α : Type*} {c : List α}
    (hck : c.length ≤ 1) : c.Nodup := by
  cases c with
  | nil => exact List.nodup_nil
  | cons a l =>
    cases l with
    | nil => exact List.nodup_singleton a
    | cons b l =>
      exfalso
      simp only [List.length_cons] at hck
      omega

/-- **No deterministic online pager beats the ratio $k$.** Let $k \ge 1$ and let $A$ be a
deterministic online pager with cache size $k$ on the $k + 1$ pages $0, \dots, k$, started in
any state $q$. For all natural numbers $c$ and $d$ with $c < k d$ and every natural number $b$,
some request sequence $\sigma$ satisfies $c m + b < d a$, where $a$ is the number of misses of
$A$ serving $\sigma$ from $q$ and $m$ is the number of misses of the furthest-in-future manager
with capacity $k$ serving $\sigma$ from the empty cache. -/
theorem deterministic_lower_bound {k : ℕ} (hk : 1 ≤ k) (A : OnlinePager (Fin (k + 1)) k)
    (q : A.State) {c d : ℕ} (hc : c < k * d) (b : ℕ) :
    ∃ σ : List (Fin (k + 1)), c * misses (furthestInFuture k σ []).1 + b < d * A.misses q σ := by
  obtain ⟨σ, hσ⟩ := not_competitive_of_lt hk (restartPager A q) hc b
  have heq : (restartPager A q).misses (restartPager A q).init σ = A.misses q σ :=
    restartPager_misses A q _ σ
  rw [heq] at hσ
  exact ⟨σ, hσ⟩

/-- **The lower bound on legal traces.** Let $k \ge 1$ and let $A$ be a deterministic online
pager with cache size $k$ on the $k + 1$ pages $0, \dots, k$ whose every step is a legal
transition of the cache system with capacity $k$ for the requested page. For every state $q$,
all natural numbers $c$ and $d$ with $c < k d$ and every natural number $b$, there are a request
sequence $\sigma$ and a legal trace from the cache of $q$ to the cache that $A$ reaches on
$\sigma$, serving exactly $\sigma$, whose number $a$ of misses satisfies $c m + b < d a$, where
$m$ is the number of misses of the furthest-in-future manager with capacity $k$ serving
$\sigma$ from the empty cache. -/
theorem legal_lower_bound {k : ℕ} (hk : 1 ≤ k) (A : OnlinePager (Fin (k + 1)) k)
    (hstep : ∀ (q : A.State) (p : Fin (k + 1)), ∃ e : CacheEvent (Fin (k + 1)),
      e.request = p ∧ (cacheLTS k).Tr (A.cache q) e (A.cache (A.step q p)))
    (q : A.State) {c d : ℕ} (hc : c < k * d) (b : ℕ) :
    ∃ (σ : List (Fin (k + 1))) (events : List (CacheEvent (Fin (k + 1)))),
      (cacheLTS k).MTr (A.cache q) events (A.cache (σ.foldl A.step q)) ∧
      events.map CacheEvent.request = σ ∧
      c * misses (furthestInFuture k σ []).1 + b < d * misses events := by
  obtain ⟨σ, hσ⟩ := deterministic_lower_bound hk A q hc b
  obtain ⟨events, hMTr, hmap, hmiss⟩ := exists_trace_of_tr A hstep q σ
  refine ⟨σ, events, hMTr, hmap, ?_⟩
  rwa [hmiss]

/-- **Capacity one.** Let $c$ be a list of at most one page. For every request sequence
$\sigma$, the trace of LRU with capacity $1$ serving $\sigma$ from $c$, FIFO with capacity $1$
serving $\sigma$ from $c$, and the furthest-in-future manager with capacity $1$ serving
$\sigma$ from $c$ have the same number of misses. -/
theorem capacity_one {α : Type*} [DecidableEq α] {c : List α} (hck : c.length ≤ 1)
    (σ : List α) :
    misses (lruTrace 1 c σ) = misses (furthestInFuture 1 σ c).1 ∧
      policyMisses (fifoStep 1) c σ = misses (furthestInFuture 1 σ c).1 := by
  have hnd : c.Nodup := nodup_of_length_le_one hck
  obtain ⟨_, _, hmissL⟩ := lruTrace_spec c σ hnd hck
  obtain ⟨hlegF, _, _, _⟩ := furthestInFuture_legal 1 σ c hnd hck
  have hmapF := furthestInFuture_requests 1 σ c hnd hck
  have hF : misses (furthestInFuture 1 σ c).1 = lruMisses 1 c σ := by
    have h := misses_eq_lruMisses_one hlegF hck
    rwa [hmapF] at h
  refine ⟨?_, ?_⟩
  · rw [hmissL]
    exact hF.symm
  · obtain ⟨events, hlegE, hmapE, hmissE⟩ := exists_trace_fifoStep hck σ
    have hE : misses events = lruMisses 1 c σ := by
      have h := misses_eq_lruMisses_one hlegE hck
      rwa [hmapE] at h
    rw [← hmissE, hE]
    exact hF.symm

end Cslib.Algorithms.Lean.Online.PagingSourceEndpoint
