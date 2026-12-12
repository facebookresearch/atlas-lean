/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PreventiveEdgeDropping

/-!
# Tests for the SIR epidemic on a network with preventive edge dropping

Witnesses for the definitions of `Domains.Biology.Epidemiology.PreventiveEdgeDropping`:

* a regular network (every degree `3`): `μ_D = 3`, `σ_D² = 0`, `f_D(s) = s³`, `f_D'(s) = 3 s²`,
  `P(D ≥ 2) = 1` and `R₀ = 2 β / (β + γ + ω)`, so `R₀ = 1` for `β = γ = 1` and `ω = 0`, and
  dropping edges (`ω = 1`) lowers it to `2 / 3`;
* degrees `1` and `3` with probability `1/2` each: `μ_D = 2`, `σ_D² = 1` and
  `R₀ = 3 β / (2 (β + γ + ω))`;
* a degree law with `P(D ≥ 2) = 0` (degrees `0` and `1`): `R₀ = 0`;
* the Malthusian growth rate of the regular network, and the Euler–Lotka equation;
* the effective-degree system is satisfiable: without a seed, the constant profile `x_i = p_i`,
  `y_i = 0`, `z_E = 0` solves it (nothing happens); and it is not vacuous in the other
  direction: with a seed of positive stubs, the constant initial profile does not solve it, since
  the infective pressure is positive and the susceptibles with stubs lose mass.
-/

open Finset Filter Set
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.PreventiveEdgeDropping

open Domains.Biology.Epidemiology.PreventiveEdgeDropping

/-- The regular network of degree `3`. -/
noncomputable def regular : DegreeLaw 3 where
  p k := if k = 3 then 1 else 0
  nonneg k := by split_ifs <;> norm_num
  eq_zero_of_lt k hk := by simp; omega
  sum_eq_one := by simp
  mean_pos := by simp

/-- Degrees `1` and `3` with probability `1/2` each. -/
noncomputable def mixed : DegreeLaw 3 where
  p k := if k = 1 ∨ k = 3 then 1 / 2 else 0
  nonneg k := by split_ifs <;> norm_num
  eq_zero_of_lt k hk := by
    have h1 : k ≠ 1 := by omega
    have h3 : k ≠ 3 := by omega
    simp [h1, h3]
  sum_eq_one := by simp [Finset.sum_range_succ]; norm_num
  mean_pos := by simp [Finset.sum_range_succ]; norm_num

/-- Degrees `0` and `1` with probability `1/2` each, so no individual has two neighbours. -/
noncomputable def sparse : DegreeLaw 1 where
  p k := if k ≤ 1 then 1 / 2 else 0
  nonneg k := by split_ifs <;> norm_num
  eq_zero_of_lt k hk := by simp; omega
  sum_eq_one := by simp [Finset.sum_range_succ]; norm_num
  mean_pos := by simp [Finset.sum_range_succ]

private lemma regular_mean : regular.mean = 3 := by
  simp [DegreeLaw.mean, regular]

private lemma regular_variance : regular.variance = 0 := by
  rw [DegreeLaw.variance, regular_mean]
  simp [regular]

private lemma mixed_mean : mixed.mean = 2 := by
  simp [DegreeLaw.mean, mixed, Finset.sum_range_succ]
  norm_num

private lemma mixed_variance : mixed.variance = 1 := by
  rw [DegreeLaw.variance, mixed_mean]
  simp [mixed, Finset.sum_range_succ]
  norm_num

private lemma sparse_mean : sparse.mean = 1 / 2 := by
  simp [DegreeLaw.mean, sparse, Finset.sum_range_succ]

private lemma sparse_variance : sparse.variance = 1 / 4 := by
  rw [DegreeLaw.variance, sparse_mean]
  simp [sparse, Finset.sum_range_succ]
  norm_num

example (s : ℝ) : regular.pgf s = s ^ 3 := by
  simp [DegreeLaw.pgf, pgf, regular]

example (s : ℝ) : regular.pgfDeriv s = 3 * s ^ 2 := by
  simp [DegreeLaw.pgfDeriv, pgfDeriv, regular]

example : regular.probAtLeastTwo = 1 := by
  simp [DegreeLaw.probAtLeastTwo, regular]

example : sparse.probAtLeastTwo = 0 := by
  simp [DegreeLaw.probAtLeastTwo, sparse, Finset.sum_filter, Finset.sum_range_succ]

/-- On the regular network, `R₀ = 2 β / (β + γ + ω)`. -/
example (β γ ω : ℝ) : reproductionNumber regular β γ ω = β / (β + γ + ω) * 2 := by
  rw [reproductionNumber, regular_mean, regular_variance]
  norm_num

/-- Without dropping, `β = γ = 1` is critical on the regular network. -/
example : reproductionNumber regular 1 1 0 = 1 := by
  simp [reproductionNumber, regular_mean, regular_variance]; norm_num

/-- Dropping edges at rate `1` lowers the reproduction number to `2 / 3`. -/
example : reproductionNumber regular 1 1 1 = 2 / 3 := by
  simp [reproductionNumber, regular_mean, regular_variance]; norm_num

/-- On the network with degrees `1` and `3`, `R₀ = 3 β / (2 (β + γ + ω))`, here `3 / 4`. -/
example : reproductionNumber mixed 1 1 0 = 3 / 4 := by
  simp [reproductionNumber, mixed_mean, mixed_variance]; norm_num

/-- With no individual of degree `≥ 2`, there is nothing to spread along: `R₀ = 0`. -/
example (β γ ω : ℝ) : reproductionNumber sparse β γ ω = 0 := by
  simp [reproductionNumber, sparse_mean, sparse_variance]
  norm_num

/-- On the regular network, the Malthusian growth rate is `β - γ - ω`. -/
example (β γ ω : ℝ) : malthusianParameter regular β γ ω = β - γ - ω := by
  simp [malthusianParameter, regular_mean, regular_variance]; ring

/-- The Euler–Lotka equation holds on the regular network. -/
example : (regular.mean - 1 + regular.variance / regular.mean) * 1 /
    (malthusianParameter regular 1 1 0 + 1 + 1 + 0) = 1 :=
  euler_lotka_malthusianParameter regular one_pos
    (by rw [regular_mean, regular_variance]; norm_num)

example (β γ ω : ℝ) : reproductionNumber regular β γ ω = reproductionNumber regular β (γ + ω) 0 :=
  reproductionNumber_add_recovery regular β γ ω

/-- The zero seed is a seed. -/
example : IsSeed regular (fun _ => 0) where
  nonneg _ := le_rfl
  le k := by simp [regular]; split_ifs <;> norm_num

/-- A seed of mass `1/10` among the degree-`3` individuals, with `3/10` stubs. -/
noncomputable def seed : ℕ → ℝ := fun k => if k = 3 then 1 / 10 else 0

example : IsSeed regular seed where
  nonneg k := by simp only [seed]; split_ifs <;> norm_num
  le k := by simp only [seed, regular]; split_ifs <;> norm_num

example : seedMass 3 seed = 1 / 10 := by simp [seedMass, seed]

example : seedStubs 3 seed = 3 / 10 := by simp [seedStubs, seed]; norm_num

/-- Without a seed, the constant profile `x_i = p_i`, `y_i = 0`, `z_E = 0` solves the system. -/
example (β γ ω : ℝ) :
    IsSolution regular β γ ω (fun _ => 0) (fun i _ => regular.p i) (fun _ _ => 0) (fun _ => 0) where
  x_zero i := by simp
  y_zero i := by simp
  zE_zero := by simp
  x_eq_zero i hi t _ := by simp [regular]; omega
  y_eq_zero i hi t _ := by simp
  hasDerivWithinAt_x i t _ := by
    simpa [infectivePressure, stubs] using hasDerivWithinAt_const t (Ici 0) (regular.p i)
  hasDerivWithinAt_y i t _ := by
    simpa [infectivePressure, stubs] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  hasDerivWithinAt_zE t _ := by
    simpa [infectivePressure, stubs] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)

/-- With the seed, the constant initial profile is not a solution: at `t = 0` the infective
pressure is `ρ_E = (3/10) / 3 = 1/10` for the regular network, and `x_3' = -β ρ_E 3 x_3 < 0`
for `β > 0` (the equation holds at `i = 3` only if the derivative of the constant `x_3` is
that value). -/
example {β γ ω : ℝ} (hβ : 0 < β) (hω : 0 ≤ ω) :
    ¬ IsSolution regular β γ ω seed (fun i _ => regular.p i - seed i) (fun i _ => seed i)
      (fun _ => 0) := by
  intro h
  have h0 := h.hasDerivWithinAt_x 3 0 le_rfl
  have hc : HasDerivWithinAt (fun _ : ℝ => regular.p 3 - seed 3) 0 (Ici 0) 0 :=
    hasDerivWithinAt_const _ _ _
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h0 hc
  simp [infectivePressure, stubs, regular, seed, Finset.sum_range_succ] at heq
  norm_num at heq
  linarith

/-- A profile that jumps is not a solution: the constant profile `x_i = p_i` of the zero-seed
solution, switched to `0` at `t = 1`, is not continuous at `1`, so it has no derivative within
`[0, ∞)` there. (A derivative within `[t, ∞)` at `t` alone would accept it.) -/
example (β γ ω : ℝ) :
    ¬ IsSolution regular β γ ω (fun _ => 0) (fun i t => if t < 1 then regular.p i else 0)
      (fun _ _ => 0) (fun _ => 0) := by
  intro h
  have hc := (h.hasDerivWithinAt_x 3 1 zero_le_one).continuousWithinAt.mono
    (fun t ht => le_of_lt ht.1 : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ici 0)
  have : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    right_nhdsWithin_Ioo_neBot (show (0 : ℝ) < 1 by norm_num)
  have h1 : Tendsto (fun t : ℝ => if t < 1 then regular.p 3 else 0) (𝓝[Set.Ioo (0 : ℝ) 1] 1)
      (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ht.2, regular]
  have := tendsto_nhds_unique hc h1
  simp at this

/-- The probability generating function has the derivative `pgfDeriv`, takes the value `1` at
`1`, and its derivative at `1` is the mean degree. -/
example : HasDerivAt regular.pgf (regular.pgfDeriv 2) 2 :=
  hasDerivAt_pgf 3 regular.p 2

example : regular.pgf 1 = 1 := regular.pgf_one

example : regular.pgfDeriv 1 = 3 := by rw [regular.pgfDeriv_one, regular_mean]

end DomainsTest.Biology.Epidemiology.PreventiveEdgeDropping
