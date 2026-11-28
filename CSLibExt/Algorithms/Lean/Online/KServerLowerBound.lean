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
Deterministic k-server lower bound on the uniform metric by reduction to paging
(Borodin–El-Yaniv, ch. 10). This file has the uniform metric, the per-miss
move bound, the strategy-to-pager bridge, and the ratio step (conditional on
the optimum-side bound); the optimum conversion remains.
-/

namespace Cslib.Algorithms.Lean.Online.KServer

open CompetitiveFramework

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

theorem uniform_d (m : ℕ) (x y : Fin m) :
    (uniform m).d x y = if x = y then (0 : ℚ) else 1 := rfl

/-- On the uniform metric, moving from a configuration not covering `r`
to one covering `r` costs at least 1. -/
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

/-- A k-server strategy as an online pager: the pager state is the
request history and its cache is the strategy's current configuration. -/
def pagerOf [NeZero k] (C₀ : Fin k → Fin (k + 1))
    (A : CompetitiveFramework.Strategy (Fin (k + 1)) (Fin k → Fin (k + 1))) :
    Paging.OnlinePager (Fin (k + 1)) k where
  State := List (Fin (k + 1))
  init := []
  cache q := List.ofFn (if q = [] then C₀ else A q)
  step q p := q ++ [p]
  cache_le q := by simp

/-- The pager's misses never exceed the strategy's k-server cost. -/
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
        show List.ofFn (if ρ = [] then C₀ else A ρ) = List.ofFn C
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

/-- If the framework optimum is at most the furthest-in-future miss
count on every input, no deterministic algorithm beats ratio `k` on
the uniform metric. -/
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

end Cslib.Algorithms.Lean.Online.KServer
