/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Discrete-time Ramsey–Cass–Koopmans economy
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace WantedExt.Economics.RamseyCassKoopmans

structure EconomyData where
  population : ℝ
  β : ℝ
  δ : ℝ
  production : ℝ → ℝ
  utility : ℝ → ℝ
  feasible : ℝ → Set ((ℕ → ℝ) × (ℕ → ℝ))
  utilityValue : (ℕ → ℝ) → EReal → Prop
  optimal : ℝ → Set ((ℕ → ℝ) × (ℕ → ℝ))

/-- **Discrete-time Ramsey–Cass–Koopmans economy.** For arbitrary supplied parameters
`β`, `δ`, `f`, and `u` satisfying the following hypotheses, the economy has population
one, discount factor `β`, depreciation rate `δ`, production `f`, and utility `u`.
The hypotheses are `0 < β < 1` and `0 < δ ≤ 1`. Production is nonnegative and continuous
on `[0, ∞)`, vanishes at zero, and is twice continuously differentiable on `(0, ∞)`,
with `f' > 0`, `f'' < 0`, `f'(0+) = +∞`, and `f'(+∞) = 0`. Utility is twice continuously
differentiable on `(0, ∞)`, with `u' > 0`, `u'' < 0`, and `u'(0+) = +∞`.
Production and utility are represented by real extensions outside their stated domains;
no conditions are imposed there.

For `k₀ > 0`, a path `(c, k)` is feasible exactly when `k 0 = k₀` and, for every
natural `t`, `c t > 0`, `k (t + 1) > 0`, and
`c t + k (t + 1) = f (k t) + (1 - δ) * k t`.
The lifetime-utility relation assigns `v` precisely when the chronological partial sums
`∑ t < T, β ^ t * u (c t)` tend to `v` in the extended reals. This convention permits
infinite limits and imposes no finite-utility restriction. An optimal path is feasible,
has such a value, and maximizes it over all feasible path/value pairs. This defines the
planner's problem without asserting the existence of an optimal path.

Source: N. L. Stokey, R. E. Lucas Jr., and E. C. Prescott, *Recursive Methods in Economic
Dynamics* (1989), Chapter 2, Section 2.1 (pp. 9–13), and Section 5.1 (pp. 102–108),
https://doi.org/10.2307/j.ctvjnrt76. Continuous-time origins: F. P. Ramsey,
"A Mathematical Theory of Saving" (1928), Section I (pp. 543–550),
https://doi.org/10.2307/2224098; D. Cass, "Optimum Growth in an Aggregative Model of Capital
Accumulation" (1965), Section 1 (pp. 233–235), https://doi.org/10.2307/2295827. -/
def_wanted ramseyCassKoopmansEconomy (β δ : ℝ) (f u : ℝ → ℝ)
    (hβ : 0 < β ∧ β < 1)
    (hδ : 0 < δ ∧ δ ≤ 1)
    (hf_nonneg : ∀ k ∈ Ici 0, 0 ≤ f k)
    (hf_continuous : ContinuousOn f (Ici 0))
    (hf_contDiff : ContDiffOn ℝ 2 f (Ioi 0))
    (hf_zero : f 0 = 0)
    (hf_deriv_pos : ∀ k ∈ Ioi 0, 0 < deriv f k)
    (hf_deriv2_neg : ∀ k ∈ Ioi 0, deriv (deriv f) k < 0)
    (hf_inada_zero : Tendsto (deriv f) (𝓝[>] 0) atTop)
    (hf_inada_top : Tendsto (deriv f) atTop (𝓝 0))
    (hu_contDiff : ContDiffOn ℝ 2 u (Ioi 0))
    (hu_deriv_pos : ∀ c ∈ Ioi 0, 0 < deriv u c)
    (hu_deriv2_neg : ∀ c ∈ Ioi 0, deriv (deriv u) c < 0)
    (hu_inada_zero : Tendsto (deriv u) (𝓝[>] 0) atTop) :
    { E : EconomyData //
      E.population = 1 ∧
      E.β = β ∧ E.δ = δ ∧ E.production = f ∧ E.utility = u ∧
      (∀ k₀ p, p ∈ E.feasible k₀ ↔
        0 < k₀ ∧ p.2 0 = k₀ ∧
          ∀ t : ℕ, 0 < p.1 t ∧ 0 < p.2 (t + 1) ∧
            p.1 t + p.2 (t + 1) = E.production (p.2 t) + (1 - E.δ) * p.2 t) ∧
      (∀ c v, E.utilityValue c v ↔
        Tendsto (fun T : ℕ => ((∑ t ∈ Finset.range T, E.β ^ t * E.utility (c t) : ℝ) :
          EReal)) atTop (𝓝 v)) ∧
      (∀ k₀ p, p ∈ E.optimal k₀ ↔
        p ∈ E.feasible k₀ ∧ ∃ v : EReal, E.utilityValue p.1 v ∧
          IsMaxOn (fun q : ((ℕ → ℝ) × (ℕ → ℝ)) × EReal => q.2)
            {q | q.1 ∈ E.feasible k₀ ∧ E.utilityValue q.1.1 q.2} (p, v)) }

end WantedExt.Economics.RamseyCassKoopmans
