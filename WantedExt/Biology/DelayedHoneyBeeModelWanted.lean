/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.DelayedHoneyBeeModel
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Nonlinear stability for compatible histories of the delayed honey bee model

The sign of a characteristic root is not a nonlinear stability theorem. These statements use
solutions of the original two delay equations and the uniform topology on histories.
-/

@[expose] public section

namespace WantedExt.Biology.DelayedHoneyBee

open Domains.Biology.DelayedHoneyBee Set Filter Topology

/-- Lyapunov stability of the constant state `e` relative to compatible nonnegative histories:
for every `ε > 0` there exists `δ > 0` such that every model solution initially within uniform
distance `δ` of `e` on `[-τ,0]` stays within `ε` at every nonnegative time. The product distance
is the maximum of the two coordinate distances.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, §3, phase space and Theorems 3.2–3.4. -/
def Stable (p : Parameters) (e : ℝ × ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ B H : ℝ → ℝ, p.IsSolution B H →
    (∀ s ∈ Icc (-p.τ) 0, dist (B s, H s) e < δ) → ∀ t ≥ 0, dist (B t, H t) e < ε

/-- Local asymptotic stability is Lyapunov stability together with attraction: for some `δ > 0`,
every compatible solution initially within `δ` of `e` throughout `[-τ,0]` converges to `e`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, §3, Theorems 3.2–3.4. -/
def LocallyAsymptoticallyStable (p : Parameters) (e : ℝ × ℝ) : Prop :=
  Stable p e ∧ ∃ δ > (0 : ℝ), ∀ B H : ℝ → ℝ, p.IsSolution B H →
    (∀ s ∈ Icc (-p.τ) 0, dist (B s, H s) e < δ) → Tendsto (fun t => (B t, H t)) atTop (𝓝 e)

/-- Extinction is locally asymptotically stable for positive `r,K,db,dh,τ` and `α ≥ 0`,
relative to compatible nonnegative continuous histories. This local assertion uses no
subcritical restriction on the egg-laying rate.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Theorem 3.2. -/
theorem_wanted extinction_local_stability (p : Parameters) :
    LocallyAsymptoticallyStable p (0, 0)

/-- In the unregulated model (`α = 0`), when `r > 2 dh exp(db τ) √K`, the lower positive
equilibrium is Lyapunov unstable and the upper is locally asymptotically stable, relative to
compatible histories. All other model parameters are positive.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `α = 0`.
Hypothesis: `r > 2 dh exp(db τ) √K`.
Sources: Chen et al., arXiv:2003.09796v1, Theorem 3.3. -/
theorem_wanted unregulated_bistability (p : Parameters) (ha : p.α = 0)
    (hr : 2 * p.dh * Real.exp (p.db * p.τ) * Real.sqrt p.K < p.r) :
    ¬Stable p (p.ratio * p.lower, p.lower) ∧
      LocallyAsymptoticallyStable p (p.ratio * p.upper, p.upper)

/-- At `α = 0` and `dh = r exp(-db τ)/(2 √K)`, the merged positive equilibrium is not locally
asymptotically stable relative to compatible histories. The other model parameters are positive.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `α = 0`.
Hypothesis: `dh = r exp(-db τ)/(2 √K)`.
Sources: Chen et al., arXiv:2003.09796v1, Theorem 3.4 for the equilibrium and equation (23) for
the negative quadratic leading term. The source does not prove the failure of local asymptotic
stability stated here: the printed conclusion differs from the two-sided behavior of that normal
form. -/
theorem_wanted critical_not_locally_asymptotically_stable (p : Parameters) (ha : p.α = 0)
    (hc : p.dh = p.r * p.survival / (2 * Real.sqrt p.K)) :
    ¬LocallyAsymptoticallyStable p (p.r * (1 - p.survival) / (2 * p.db), Real.sqrt p.K)

end WantedExt.Biology.DelayedHoneyBee
