/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.Online.KServer
public import CSLibExt.Algorithms.Lean.Online.PagingLowerBound
import Mathlib.Tactic

@[expose] public section

/-!
Deterministic k-server lower bound on the `(k+1)`-point uniform metric by
reduction to paging (Borodin–El-Yaniv, Online Computation and Competitive
Analysis, 1998, §10.3; M. S. Manasse, L. A. McGeoch and D. D. Sleator,
*Competitive algorithms for server problems*, J. Algorithms 11(2), 1990, §5).

Throughout, `k ≥ 1` servers move on the points `Fin (k + 1)` at mutual
distance 1 (`uniform`). This file has:

* `matchDist_ge_one_of_not_cover`: moving from a configuration without a server
  at `r` to one with a server at `r` costs at least 1;
* `pagerOf`, `pagerOf_misses_le_algCost`: a k-server strategy read as a pager,
  whose misses are at most the strategy's cost when the strategy is feasible;
* `exists_step_of_Tr`, `exists_trace_of_MTr`: any legal cache run from the empty
  cache converts to a feasible k-server trace costing at most its miss count
  (a hit costs 0; a miss costs at most 1, possibly 0);
* `optCost_uniform_le_furthest`: the offline optimum is at most the
  furthest-in-future miss count from the empty cache;
* `additiveLowerBound_uniform`: no deterministic online algorithm is better
  than k-competitive on this metric.
-/

namespace Cslib.Algorithms.Lean.Online.KServer

open CompetitiveFramework
open Cslib.Algorithms.Lean.OfflineCaching

variable {k : ℕ}

/-- The uniform metric on `Fin m`: every two distinct points are at distance 1. -/
def uniform (m : ℕ) : RatMetric (Fin m) where
  d x y := if x = y then 0 else 1
  d_self x := by simp
  d_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  d_triangle x y z := by
    by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all
  eq_of_d_eq_zero := by
    intro x y h
    by_contra hne
    simp [hne] at h

/-- The uniform distance on `Fin m` is 0 on equal points and 1 otherwise. -/
theorem uniform_d (m : ℕ) (x y : Fin m) :
    (uniform m).d x y = if x = y then (0 : ℚ) else 1 := rfl

/-- On the `(k+1)`-point uniform metric, moving from a configuration `A` of `k`
servers with no server at `r` to a configuration `B` with a server at `r` costs
at least 1 in matching distance. -/
theorem matchDist_ge_one_of_not_cover (A B : Fin k → Fin (k + 1)) (r : Fin (k + 1))
    (hA : ∀ i, A i ≠ r) (hB : ∃ i, B i = r) :
    1 ≤ RatMetric.matchDist (uniform (k + 1)) A B := by
  unfold RatMetric.matchDist
  apply Finset.le_inf'
  intro π _
  obtain ⟨j, hj⟩ := hB
  have hBj : B (π (π.symm j)) = r := by rw [Equiv.apply_symm_apply π j, hj]
  have h1 : (uniform (k + 1)).d (A (π.symm j)) (B (π (π.symm j))) = 1 := by
    rw [hBj, uniform_d]
    simp [hA (π.symm j)]
  calc (1 : ℚ) = (uniform (k + 1)).d (A (π.symm j)) (B (π (π.symm j))) := h1.symm
    _ ≤ ∑ i, (uniform (k + 1)).d (A i) (B (π i)) :=
        Finset.single_le_sum (fun i _ => (uniform (k + 1)).d_nonneg _ _) (Finset.mem_univ _)

/-- A k-server strategy `A` on the `(k+1)`-point uniform metric, started at `C₀`,
read as an online pager with cache size `k`: the pager state is the request
history, and its cache lists the strategy's current configuration (`C₀` before
any request). Feasibility of `A` is not required here. -/
def pagerOf [NeZero k] (C₀ : Fin k → Fin (k + 1))
    (A : CompetitiveFramework.Strategy (Fin (k + 1)) (Fin k → Fin (k + 1))) :
    Paging.OnlinePager (Fin (k + 1)) k where
  State := List (Fin (k + 1))
  init := []
  cache q := List.ofFn (if q = [] then C₀ else A q)
  step q p := q ++ [p]
  cache_le q := by simp

/-- For `k ≥ 1` and a feasible k-server strategy `A` on the `(k+1)`-point uniform
metric started at `C₀`, the induced pager's misses on any request list are at
most the strategy's cost. -/
theorem pagerOf_misses_le_algCost [NeZero k] (C₀ : Fin k → Fin (k + 1))
    (A : CompetitiveFramework.Strategy (Fin (k + 1)) (Fin k → Fin (k + 1)))
    (hA : CompetitiveFramework.StrategyFeasible ((uniform (k + 1)).kServer C₀) A)
    (σ : List (Fin (k + 1))) :
    ((pagerOf C₀ A).misses [] σ : ℝ)
      ≤ CompetitiveFramework.algCost ((uniform (k + 1)).kServer C₀) A σ := by
  have hmiss : ∀ (ρ : List (Fin (k + 1))) (r : Fin (k + 1)) (σ' : List (Fin (k + 1))),
      (pagerOf C₀ A).misses ρ (r :: σ')
        = (if r ∈ (pagerOf C₀ A).cache ρ then 0 else 1)
          + (pagerOf C₀ A).misses ((pagerOf C₀ A).step ρ r) σ' :=
    fun _ _ _ => rfl
  have hstep : ∀ (ρ : List (Fin (k + 1))) (r : Fin (k + 1)),
      (pagerOf C₀ A).step ρ r = ρ ++ [r] :=
    fun _ _ => rfl
  have hmissNil : ∀ ρ : List (Fin (k + 1)), (pagerOf C₀ A).misses ρ [] = 0 :=
    fun _ => rfl
  have hrun : ∀ (ρ : List (Fin (k + 1))) (r : Fin (k + 1)) (σ' : List (Fin (k + 1))),
      CompetitiveFramework.runFrom A ρ (r :: σ')
        = (r, A (ρ ++ [r])) :: CompetitiveFramework.runFrom A (ρ ++ [r]) σ' := by
    intro ρ r σ'
    simp [CompetitiveFramework.runFrom]
  have hrunNil : ∀ ρ : List (Fin (k + 1)),
      CompetitiveFramework.runFrom A ρ [] = [] := by
    intro ρ
    simp [CompetitiveFramework.runFrom]
  have htc : ∀ (C C' : Fin k → Fin (k + 1)) (r : Fin (k + 1))
      (τ : List (Fin (k + 1) × (Fin k → Fin (k + 1)))),
      RatMetric.traceCost (uniform (k + 1)) C ((r, C') :: τ)
        = RatMetric.matchDist (uniform (k + 1)) C C'
          + RatMetric.traceCost (uniform (k + 1)) C' τ :=
    fun _ _ _ _ => rfl
  have htcNil : ∀ C : Fin k → Fin (k + 1),
      RatMetric.traceCost (uniform (k + 1)) C [] = 0 :=
    fun _ => rfl
  have hmem : ∀ (past ρ : List (Fin (k + 1))) (r : Fin (k + 1)),
      (r, A (past ++ ρ ++ [r]))
        ∈ CompetitiveFramework.runFrom A past (ρ ++ [r]) := by
    intro past ρ r
    induction ρ generalizing past with
    | nil =>
      simp [CompetitiveFramework.runFrom]
    | cons s ρ ih =>
      simp only [List.cons_append, CompetitiveFramework.runFrom, List.mem_cons]
      right
      have h := ih (past ++ [s])
      have heq : past ++ (s :: ρ) ++ [r] = (past ++ [s]) ++ ρ ++ [r] := by
        simp [List.append_assoc, List.cons_append, List.nil_append]
      rw [heq]
      exact h
  have gen : ∀ (σ ρ : List (Fin (k + 1))) (C : Fin k → Fin (k + 1)),
      C = (if ρ = [] then C₀ else A ρ) →
      ((pagerOf C₀ A).misses ρ σ : ℝ)
        ≤ (RatMetric.traceCost (uniform (k + 1)) C
            (CompetitiveFramework.runFrom A ρ σ) : ℝ) := by
    intro σ ρ C hC
    induction σ generalizing ρ C hC with
    | nil =>
      rw [hmissNil ρ, hrunNil ρ, htcNil C]
      simp
    | cons r σ' ih =>
      have hC' : A (ρ ++ [r]) = (if ρ ++ [r] = [] then C₀ else A (ρ ++ [r])) := by
        simp
      have IH := ih (ρ ++ [r]) (A (ρ ++ [r])) hC'
      have hcache : (pagerOf C₀ A).cache ρ = List.ofFn C := by
        change List.ofFn (if ρ = [] then C₀ else A ρ) = List.ofFn C
        rw [← hC]
      rw [hmiss, hstep, hrun, htc]
      by_cases hcond : r ∈ (pagerOf C₀ A).cache ρ
      · simp only [hcond, ↓reduceIte]
        push_cast
        have hnn : (0 : ℝ)
            ≤ (RatMetric.matchDist (uniform (k + 1)) C (A (ρ ++ [r])) : ℝ) := by
          exact_mod_cast RatMetric.matchDist_nonneg (uniform (k + 1)) C (A (ρ ++ [r]))
        linarith
      · simp only [hcond, ↓reduceIte]
        rw [hcache, List.mem_ofFn] at hcond
        push_cast
        have hnot : ∀ i, C i ≠ r := fun i hi => hcond ⟨i, hi⟩
        have hcov : ∃ i, A (ρ ++ [r]) i = r := by
          have hfeas := hA (ρ ++ [r]) trivial
          have hm : (r, A (ρ ++ [r]))
              ∈ CompetitiveFramework.run A (ρ ++ [r]) := by
            have h := hmem [] ρ r
            simpa [CompetitiveFramework.run] using h
          exact hfeas _ hm
        have hge : (1 : ℝ)
            ≤ (RatMetric.matchDist (uniform (k + 1)) C (A (ρ ++ [r])) : ℝ) := by
          exact_mod_cast matchDist_ge_one_of_not_cover C (A (ρ ++ [r])) r hnot hcov
        linarith
  have h := gen σ [] C₀ (by simp)
  exact h

/-- For `k ≥ 1` on the `(k+1)`-point uniform metric started at `C₀`: if the
offline optimum is at most the furthest-in-future miss count from the empty
cache on every request list, then no feasible deterministic online strategy is
better than k-competitive (for every ratio `0 ≤ c < k` and additive constant
`b ≥ 0` some request list makes its cost exceed `c · OPT + b`). -/
theorem additiveLowerBound_uniform_of_optCost_le_misses [NeZero k] (hk : 1 ≤ k)
    (C₀ : Fin k → Fin (k + 1))
    (hOPT : ∀ σ : List (Fin (k + 1)),
      CompetitiveFramework.optCost ((uniform (k + 1)).kServer C₀) σ
        ≤ ENNReal.ofReal ((Cslib.Algorithms.Lean.OfflineCaching.misses
          (Cslib.Algorithms.Lean.OfflineCaching.furthestInFuture k σ []).1 : ℕ) : ℝ)) :
    CompetitiveFramework.AdditiveLowerBound ((uniform (k + 1)).kServer C₀) k := by
  unfold CompetitiveFramework.AdditiveLowerBound
  intro A hA c b hc0 hck hb0
  have hkc : (0 : ℝ) < (k : ℝ) - c := sub_pos.mpr hck
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / ((k : ℝ) - c))
  have hdpos : (0 : ℝ) < (d : ℝ) := lt_trans (one_div_pos.mpr hkc) hd
  have hmul : (1 : ℝ) < (d : ℝ) * ((k : ℝ) - c) := by
    have h := mul_lt_mul_of_pos_right hd hkc
    rwa [one_div_mul_cancel (ne_of_gt hkc)] at h
  rw [mul_sub] at hmul
  have hcd : c * (d : ℝ) < (k : ℝ) * (d : ℝ) - 1 := by linarith
  set c' : ℕ := Nat.ceil (c * (d : ℝ))
  set b' : ℕ := Nat.ceil (b * (d : ℝ))
  have hcd0 : (0 : ℝ) ≤ c * (d : ℝ) := mul_nonneg hc0 hdpos.le
  have hclt : ((c' : ℕ) : ℝ) < (k : ℝ) * (d : ℝ) := by
    have h1 : ((c' : ℕ) : ℝ) < c * (d : ℝ) + 1 := Nat.ceil_lt_add_one hcd0
    have h2 : c * (d : ℝ) + 1 < (k : ℝ) * (d : ℝ) := by linarith
    linarith
  have hc' : c' < k * d := by exact_mod_cast hclt
  obtain ⟨σ, hprov⟩ := Paging.not_competitive_of_lt hk (pagerOf C₀ A) hc' b'
  set F : ℕ := Cslib.Algorithms.Lean.OfflineCaching.misses
    (Cslib.Algorithms.Lean.OfflineCaching.furthestInFuture k σ []).1
  have hOPTσ : optCost ((uniform (k + 1)).kServer C₀) σ
      ≤ ENNReal.ofReal ((F : ℕ) : ℝ) := hOPT σ
  have hF0 : (0 : ℝ) ≤ c * ((F : ℕ) : ℝ) := mul_nonneg hc0 (Nat.cast_nonneg _)
  have hchain : ENNReal.ofReal c * optCost ((uniform (k + 1)).kServer C₀) σ
      + ENNReal.ofReal b ≤ ENNReal.ofReal (c * ((F : ℕ) : ℝ) + b) := by
    have hmul_le : ENNReal.ofReal c * optCost ((uniform (k + 1)).kServer C₀) σ
        ≤ ENNReal.ofReal c * ENNReal.ofReal ((F : ℕ) : ℝ) :=
      mul_le_mul_right hOPTσ _
    calc ENNReal.ofReal c * optCost ((uniform (k + 1)).kServer C₀) σ
          + ENNReal.ofReal b
        ≤ ENNReal.ofReal c * ENNReal.ofReal ((F : ℕ) : ℝ) + ENNReal.ofReal b :=
          add_le_add_left hmul_le _
      _ = ENNReal.ofReal (c * ((F : ℕ) : ℝ) + b) := by
          rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add hF0 hb0]
  have hbridge : (((pagerOf C₀ A).misses [] σ : ℕ) : ℝ)
      ≤ algCost ((uniform (k + 1)).kServer C₀) A σ :=
    pagerOf_misses_le_algCost C₀ A hA σ
  have hbridge' : (((pagerOf C₀ A).misses (pagerOf C₀ A).init σ : ℕ) : ℝ)
      ≤ algCost ((uniform (k + 1)).kServer C₀) A σ := hbridge
  have hprovR : ((c' * F + b' : ℕ) : ℝ)
      < ((d * (pagerOf C₀ A).misses (pagerOf C₀ A).init σ : ℕ) : ℝ) := by
    exact_mod_cast hprov
  have hle1 : (c * ((F : ℕ) : ℝ) + b) * (d : ℝ) ≤ ((c' * F + b' : ℕ) : ℝ) := by
    push_cast
    have e1 : c * (d : ℝ) * ((F : ℕ) : ℝ) ≤ ((c' : ℕ) : ℝ) * ((F : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    have e2 : b * (d : ℝ) ≤ ((b' : ℕ) : ℝ) := Nat.le_ceil _
    linarith
  have hle2 : ((d * (pagerOf C₀ A).misses (pagerOf C₀ A).init σ : ℕ) : ℝ)
      ≤ (d : ℝ) * algCost ((uniform (k + 1)).kServer C₀) A σ := by
    push_cast
    exact mul_le_mul_of_nonneg_left hbridge' hdpos.le
  have hlt : (c * ((F : ℕ) : ℝ) + b) * (d : ℝ)
      < (d : ℝ) * algCost ((uniform (k + 1)).kServer C₀) A σ :=
    lt_of_lt_of_le (lt_of_le_of_lt hle1 hprovR) hle2
  have hfinal : c * ((F : ℕ) : ℝ) + b
      < algCost ((uniform (k + 1)).kServer C₀) A σ := by
    have h := hlt
    rw [mul_comm ((d : ℝ)) (algCost ((uniform (k + 1)).kServer C₀) A σ)] at h
    exact lt_of_mul_lt_mul_right h hdpos.le
  have halgpos : (0 : ℝ) < algCost ((uniform (k + 1)).kServer C₀) A σ := by
    have hnn : (0 : ℝ) ≤ c * ((F : ℕ) : ℝ) + b := add_nonneg hF0 hb0
    linarith
  have hstrict : ENNReal.ofReal (c * ((F : ℕ) : ℝ) + b)
      < ENNReal.ofReal (algCost ((uniform (k + 1)).kServer C₀) A σ) :=
    (ENNReal.ofReal_lt_ofReal_iff halgpos).mpr hfinal
  exact ⟨σ, trivial, lt_of_le_of_lt hchain hstrict⟩


/-- On the `(k+1)`-point uniform metric, moving the single server `i` of a
configuration `C` to `r` costs exactly `d (C i) r` (0 if it is already at `r`,
1 otherwise) in matching distance. -/
theorem matchDist_update_uniform [NeZero k] (C : Fin k → Fin (k + 1)) (i : Fin k)
    (r : Fin (k + 1)) :
    RatMetric.matchDist (uniform (k + 1)) C (Function.update C i r)
      = (uniform (k + 1)).d (C i) r := by
  apply le_antisymm
  · have hle :=
      RatMetric.matchDist_le (uniform (k + 1)) C (Function.update C i r) 1
    have h1 : ∀ j, (1 : Equiv.Perm (Fin k)) j = j := fun _j => rfl
    simp only [h1] at hle
    have hsum : (∑ j, (uniform (k + 1)).d (C j) (Function.update C i r j))
        = (uniform (k + 1)).d (C i) r := by
      rw [Finset.sum_eq_single i
        (fun j _ hne => by
          simp [Function.update, hne, (uniform (k + 1)).d_self])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [Function.update]
    rw [hsum] at hle
    exact hle
  · unfold RatMetric.matchDist
    apply Finset.le_inf'
    intro π _
    by_cases hCir : C i = r
    · subst hCir
      rw [(uniform (k + 1)).d_self]
      exact Finset.sum_nonneg
        (fun j _ => (uniform (k + 1)).d_nonneg _ _)
    · rw [uniform_d]
      simp only [hCir, ↓reduceIte]
      by_contra hcon
      have hlt := lt_of_not_ge hcon
      have hval : ∀ j, (uniform (k + 1)).d (C j)
          (Function.update C i r (π j)) = 0 := by
        intro j
        have hle : (uniform (k + 1)).d (C j) (Function.update C i r (π j))
            ≤ ∑ j, (uniform (k + 1)).d (C j) (Function.update C i r (π j)) :=
          Finset.single_le_sum
            (fun j _ => (uniform (k + 1)).d_nonneg _ _) (Finset.mem_univ j)
        have h01 : (uniform (k + 1)).d (C j) (Function.update C i r (π j)) = 0 ∨
            (uniform (k + 1)).d (C j) (Function.update C i r (π j)) = 1 := by
          rw [uniform_d]
          split_ifs with h <;> simp
        rcases h01 with h0 | h1
        · exact h0
        · linarith
      have hagree : ∀ j, C j = Function.update C i r (π j) := by
        intro j
        exact (uniform (k + 1)).eq_of_d_eq_zero (hval j)
      have hcount : (∑ j, (if C j = r then (1 : ℕ) else 0))
          = (∑ j, (if Function.update C i r (π j) = r then (1 : ℕ) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hagree j]
      rw [Equiv.sum_comp π
        (fun j' => (if Function.update C i r j' = r then (1 : ℕ) else 0))] at hcount
      have hsplit : ∀ j', (if Function.update C i r j' = r then (1 : ℕ) else 0)
          = (if C j' = r then (1 : ℕ) else 0)
            + (if j' = i then (1 : ℕ) else 0) := by
        intro j'
        by_cases hji : j' = i
        · subst hji
          simp [Function.update, hCir]
        · simp [Function.update, hji]
      simp only [hsplit, Finset.sum_add_distrib] at hcount
      have hone : (∑ j', (if j' = i then (1 : ℕ) else 0)) = 1 := by
        rw [Finset.sum_eq_single i (fun j _ hne => by simp [hne])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp
      rw [hone] at hcount
      omega

/-- For `k ≥ 1`, a legal cache transition with capacity `k` on the `k + 1` pages,
from a duplicate-free cache `before` whose pages all hold a server of the
configuration `C`, is mirrored by a configuration `C'` with a server at the
request, a server on every page of the new cache, and matching distance from
`C` on the uniform metric on the `k + 1` pages at most 1 on a miss and 0 on a
hit. A miss may cost 0, for instance when a server already sits on the
requested page. -/
theorem exists_step_of_Tr [NeZero k] {before after : List (Fin (k + 1))}
    {event : OfflineCaching.CacheEvent (Fin (k + 1))}
    (hTr : (OfflineCaching.cacheLTS k).Tr before event after)
    {C : Fin k → Fin (k + 1)} (hC : ∀ x ∈ before, ∃ i, C i = x)
    (_hlen : before.length ≤ k) (hNodup : before.Nodup) :
    ∃ (r : Fin (k + 1)) (C' : Fin k → Fin (k + 1)),
      (∃ i, C' i = r) ∧
        RatMetric.matchDist (uniform (k + 1)) C C'
          ≤ (if OfflineCaching.CacheEvent.isMiss event then 1 else 0) ∧
        (∀ x ∈ after, ∃ i, C' i = x) ∧
        OfflineCaching.CacheEvent.request event = r := by
  cases event with
  | hit r =>
    change r ∈ before ∧ after.Perm before at hTr
    obtain ⟨hrmem, hperm⟩ := hTr
    refine ⟨r, C, hC r hrmem, ?_, ?_, rfl⟩
    · rw [RatMetric.matchDist_self]
      simp [OfflineCaching.CacheEvent.isMiss]
    · intro x hx
      exact hC x (hperm.mem_iff.mp hx)
  | miss r ev =>
    cases ev with
    | none =>
      change r ∉ before ∧ ((k = 0 ∧ before = [] ∧ after = []) ∨
        (before.length < k ∧ after.Perm (r :: before))) at hTr
      obtain ⟨hrmem, hor⟩ := hTr
      cases hor with
      | inl h0 =>
        obtain ⟨hk0, -, -⟩ := h0
        exact absurd hk0 (NeZero.ne k)
      | inr hlt =>
        obtain ⟨hlt', hperm⟩ := hlt
        by_cases hspare : ∃ i, C i ∉ before
        · obtain ⟨i, hi⟩ := hspare
          refine ⟨r, Function.update C i r, ⟨i, by simp [Function.update]⟩,
            ?_, ?_, rfl⟩
          · rw [matchDist_update_uniform, uniform_d]
            simp only [OfflineCaching.CacheEvent.isMiss, ↓reduceIte]
            split_ifs with h <;> simp
          · intro x hx
            have hx' : x ∈ r :: before := hperm.mem_iff.mp hx
            simp only [List.mem_cons] at hx'
            cases hx' with
            | inl hx'' =>
              subst hx''
              exact ⟨i, by simp [Function.update]⟩
            | inr hx'' =>
              obtain ⟨j, hj⟩ := hC x hx''
              have hne : j ≠ i := by
                intro h
                subst h
                exact hi (hj.symm ▸ hx'')
              exact ⟨j, by simp [Function.update, hne, hj]⟩
        · have hball : ∀ i, C i ∈ before := by
            intro i
            by_contra hi'
            exact hspare ⟨i, hi'⟩
          have hltcard :
              before.toFinset.card < (Finset.univ : Finset (Fin k)).card := by
            rw [List.toFinset_card_of_nodup hNodup, Finset.card_univ,
              Fintype.card_fin]
            exact hlt'
          have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)),
              C i ∈ before.toFinset :=
            fun i _ => List.mem_toFinset.mpr (hball i)
          obtain ⟨i, _, j, _, hne, heq⟩ :=
            Finset.exists_ne_map_eq_of_card_lt_of_maps_to hltcard hmaps
          refine ⟨r, Function.update C i r, ⟨i, by simp [Function.update]⟩,
            ?_, ?_, rfl⟩
          · rw [matchDist_update_uniform, uniform_d]
            simp only [OfflineCaching.CacheEvent.isMiss, ↓reduceIte]
            split_ifs with h <;> simp
          · intro x hx
            have hx' : x ∈ r :: before := hperm.mem_iff.mp hx
            simp only [List.mem_cons] at hx'
            cases hx' with
            | inl hx'' =>
              subst hx''
              exact ⟨i, by simp [Function.update]⟩
            | inr hx'' =>
              obtain ⟨j₀, hj₀⟩ := hC x hx''
              by_cases hji : j₀ = i
              · rw [hji] at hj₀
                refine ⟨j, ?_⟩
                simp only [Function.update, Ne.symm hne]
                rw [← heq]
                exact hj₀
              · exact ⟨j₀, by simp [Function.update, hji, hj₀]⟩
    | some v =>
      change 0 < k ∧ r ∉ before ∧ before.length = k ∧ v ∈ before ∧
        after.Perm (r :: before.erase v) at hTr
      obtain ⟨-, hrmem, -, hvmem, hperm⟩ := hTr
      obtain ⟨i, hi⟩ := hC v hvmem
      refine ⟨r, Function.update C i r, ⟨i, by simp [Function.update]⟩,
        ?_, ?_, rfl⟩
      · rw [matchDist_update_uniform, uniform_d]
        simp only [OfflineCaching.CacheEvent.isMiss, ↓reduceIte]
        split_ifs with h <;> simp
      · intro x hx
        have hx' : x ∈ r :: before.erase v := hperm.mem_iff.mp hx
        simp only [List.mem_cons] at hx'
        cases hx' with
        | inl hx'' =>
          subst hx''
          exact ⟨i, by simp [Function.update]⟩
        | inr hx'' =>
          obtain ⟨j, hj⟩ := hC x (List.mem_of_mem_erase hx'')
          by_cases hji : j = i
          · subst hji
            have hxv : x ≠ v :=
              ((List.Nodup.mem_erase_iff hNodup).mp hx'').1
            have hcontra : x = v := hj.symm.trans hi
            exact absurd hcontra hxv
          · exact ⟨j, by simp [Function.update, hji, hj]⟩

private theorem exists_trace_of_MTr_aux [NeZero k] :
    ∀ (events : List (OfflineCaching.CacheEvent (Fin (k + 1))))
      (start : List (Fin (k + 1))),
      start.Nodup → start.length ≤ k → ∀ (finalCache : List (Fin (k + 1))),
      (OfflineCaching.cacheLTS k).MTr start events finalCache →
      ∀ (C₀ : Fin k → Fin (k + 1)), (∀ x ∈ start, ∃ i, C₀ i = x) →
      ∃ τ : List (Fin (k + 1) × (Fin k → Fin (k + 1))),
        (∀ p ∈ τ, ∃ i, p.2 i = p.1) ∧
          τ.map Prod.fst = events.map OfflineCaching.CacheEvent.request ∧
          RatMetric.traceCost (uniform (k + 1)) C₀ τ ≤
            OfflineCaching.misses events := by
  intro events
  induction events with
  | nil =>
    intro start hNodup _hlen finalCache hMTr C₀ hC
    cases hMTr
    refine ⟨[], by simp, rfl, ?_⟩
    simp [RatMetric.traceCost, OfflineCaching.misses]
  | cons e es ih =>
    intro start hNodup hlen finalCache hMTr C₀ hC
    cases hMTr
    rename_i mid hTr hRest
    obtain ⟨hmidNodup, hmidlen⟩ :=
      OfflineCaching.cacheLTS_valid hTr hNodup hlen
    obtain ⟨r, C', hfeas1, hcost1, hcov', hreq⟩ :=
      exists_step_of_Tr hTr hC hlen hNodup
    obtain ⟨τ', hfeas', hmap', hcost'⟩ :=
      ih _ hmidNodup hmidlen _ hRest _ hcov'
    refine ⟨(r, C') :: τ', ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      cases hp with
      | inl hp =>
        obtain rfl := hp
        exact hfeas1
      | inr hp => exact hfeas' p hp
    · simp only [List.map_cons, hmap']
      rw [← hreq]
    · have htc : RatMetric.traceCost (uniform (k + 1)) C₀ ((r, C') :: τ')
          = RatMetric.matchDist (uniform (k + 1)) C₀ C' +
            RatMetric.traceCost (uniform (k + 1)) C' τ' := rfl
      have hm : ((OfflineCaching.misses (e :: es) : ℕ) : ℚ)
          = (if OfflineCaching.CacheEvent.isMiss e then (1 : ℚ) else 0) +
            ((OfflineCaching.misses es : ℕ) : ℚ) := by
        simp [OfflineCaching.misses, List.countP_cons, add_comm]
      rw [htc, hm]
      exact add_le_add hcost1 hcost'

/-- For `k ≥ 1`, any legal cache run with capacity `k` on the `k + 1` pages from
the empty cache converts, for every starting configuration `C₀`, to a feasible
k-server trace serving the same requests whose cost on the uniform metric is at
most the run's miss count (possibly less). -/
theorem exists_trace_of_MTr [NeZero k]
    {events : List (OfflineCaching.CacheEvent (Fin (k + 1)))}
    {finalCache : List (Fin (k + 1))}
    (hMTr : (OfflineCaching.cacheLTS k).MTr [] events finalCache) :
    ∀ C₀ : Fin k → Fin (k + 1), ∃ τ : List (Fin (k + 1) × (Fin k → Fin (k + 1))),
      (∀ p ∈ τ, ∃ i, p.2 i = p.1) ∧ τ.map Prod.fst = events.map OfflineCaching.CacheEvent.request ∧
        RatMetric.traceCost (uniform (k + 1)) C₀ τ ≤ OfflineCaching.misses events := by
  intro C₀
  exact exists_trace_of_MTr_aux events [] List.nodup_nil (Nat.zero_le _) finalCache
    hMTr C₀ (by simp)

/-- For `k ≥ 1` on the `(k+1)`-point uniform metric started at any `C₀`, the
offline optimum on every request list is at most the miss count of the
furthest-in-future cache run with capacity `k` from the empty cache. -/
theorem optCost_uniform_le_furthest [NeZero k] (C₀ : Fin k → Fin (k + 1))
    (σ : List (Fin (k + 1))) :
    CompetitiveFramework.optCost ((uniform (k + 1)).kServer C₀) σ
      ≤ ENNReal.ofReal ((Cslib.Algorithms.Lean.OfflineCaching.misses
        (Cslib.Algorithms.Lean.OfflineCaching.furthestInFuture k σ []).1 : ℕ) : ℝ) := by
  have hMTr := (OfflineCaching.furthestInFuture_legal k σ [] List.nodup_nil
    (Nat.zero_le k)).1
  obtain ⟨τ, hfeas, hmapτ, hcost⟩ := exists_trace_of_MTr hMTr C₀
  have hreq := OfflineCaching.furthestInFuture_requests k σ [] List.nodup_nil
    (Nat.zero_le k)
  have hmap : τ.map Prod.fst = σ := by rw [hmapτ, hreq]
  have hcast : ((RatMetric.traceCost (uniform (k + 1)) C₀ τ : ℚ) : ℝ)
      ≤ (((OfflineCaching.misses
        (OfflineCaching.furthestInFuture k σ []).1 : ℕ)) : ℝ) := by
    exact_mod_cast hcost
  refine (optCost_le ((uniform (k + 1)).kServer C₀) hfeas hmap).trans ?_
  exact ENNReal.ofReal_le_ofReal hcast

/-- For `k ≥ 1` and any starting configuration `C₀`, no feasible deterministic
online strategy is better than k-competitive on the `(k+1)`-point uniform
metric: for every ratio `0 ≤ c < k` and additive constant `b ≥ 0` some request
list makes its cost exceed `c · OPT + b` (Borodin–El-Yaniv, §10.3;
Manasse–McGeoch–Sleator 1990, Theorem 6). -/
theorem additiveLowerBound_uniform [NeZero k] (hk : 1 ≤ k)
    (C₀ : Fin k → Fin (k + 1)) :
    CompetitiveFramework.AdditiveLowerBound ((uniform (k + 1)).kServer C₀) k := by
  exact additiveLowerBound_uniform_of_optCost_le_misses hk C₀
    (fun σ => optCost_uniform_le_furthest C₀ σ)

end Cslib.Algorithms.Lean.Online.KServer
