/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Critical delay in a delayed Beverton–Holt recurrence

The delayed Beverton–Holt model of Streipert and Wolkowicz tracks the fecund
population `z_t ≥ 0` when newborns need `τ ≥ 1` steps to reach fecundity:
`z_{t+1} = H(z_t, z_{t-τ+1})` with
`H(x, y) = (x + a b y / M(y)) / m(x)`,
`m(x) = 1 + b + c x`, `M(x) = b β + (β - 1) c x` and `β = (1 + b)^τ`,
for parameters `a, b, c > 0` and nonnegative initial data
`(z_0, …, z_{τ-1})`. The **critical delay** is
`τ_c = log (a / b) / log (1 + b)`.

Below, `IsSolution` states the recurrence in shifted form
`z_{t+τ} = H(z_{t+τ-1}, z_t)`, which is the page's equation at index
`s = t + τ - 1`; an equilibrium is a fixed point `z⋆ = H(z⋆, z⋆)`.
Lyapunov stability (`IsStable`) is relative to nonnegative initial histories:
every `ε > 0` admits `δ > 0` such that a solution whose initial segment is
within `δ` of the equilibrium stays within `ε` of it for all time. Global
asymptotic stability is Lyapunov stability plus convergence of every solution
with admissible (nonnegative, and nonzero where the source requires it)
initial data. The undelayed case `τ = 0` is excluded throughout, as in the
source: the recurrence would be implicit and `β - 1` would vanish.

Sources: S. H. Streipert and G. S. K. Wolkowicz, "An alternative delayed
population growth difference equation model", arXiv:2010.04378 (2020),
Section 2 (model, equations for `H`, `m`, `M`, `τ_c`), Theorems 3.2, 3.6, 3.7,
3.11 and 3.14, Propositions 3.8, 3.12 and 3.13,
https://doi.org/10.48550/arXiv.2010.04378.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace WantedExt.Biology.Ecology.DelayedBevertonHoltCriticalDelayWanted

open Filter Topology

/-- `β = (1 + b)^τ`, the delay compounding factor. -/
noncomputable def beta (b : ℝ) (τ : ℕ) : ℝ := (1 + b) ^ τ

/-- `m(x) = 1 + b + c x`, the denominator of the undelayed part of `H`. -/
noncomputable def mFun (b c x : ℝ) : ℝ := 1 + b + c * x

/-- `M(x) = b β + (β - 1) c x`, the denominator of the delayed part of `H`. -/
noncomputable def MFun (b c : ℝ) (τ : ℕ) (x : ℝ) : ℝ :=
  b * beta b τ + (beta b τ - 1) * c * x

/-- The delayed Beverton–Holt update `H(x, y) = (x + a b y / M(y)) / m(x)`. -/
noncomputable def recMap (a b c : ℝ) (τ : ℕ) (x y : ℝ) : ℝ :=
  (x + a * b * y / MFun b c τ y) / mFun b c x

/-- The critical delay `τ_c = log (a / b) / log (1 + b)`. -/
noncomputable def tauCrit (a b : ℝ) : ℝ := Real.log (a / b) / Real.log (1 + b)

/-- The candidate equilibrium `z̃₊`, which `critical_delay` states is the unique positive
equilibrium exactly when `τ < ⌈τ_c⌉`:
`(-b (2 β - 1) + √(b² (2 β - 1)² + 4 b (a - b β) (β - 1))) / (2 c (β - 1))`. -/
noncomputable def posEq (a b c : ℝ) (τ : ℕ) : ℝ :=
  (-b * (2 * beta b τ - 1) +
    Real.sqrt (b ^ 2 * (2 * beta b τ - 1) ^ 2 + 4 * b * (a - b * beta b τ) * (beta b τ - 1))) /
    (2 * c * (beta b τ - 1))

/-- `z` solves the delayed recurrence: `z_{t+τ} = H(z_{t+τ-1}, z_t)` for all `t`. For `τ ≥ 1`,
with `s = t + τ - 1`, this is the model's recurrence `z_{s+1} = H(z_s, z_{s-τ+1})`. -/
def IsSolution (a b c : ℝ) (τ : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ t, z (t + τ) = recMap a b c τ (z (t + τ - 1)) (z t)

/-- `z⋆` is an equilibrium: the constant sequence at `z⋆` solves the recurrence,
equivalently `z⋆ = H(z⋆, z⋆)`. -/
def IsEquilibrium (a b c : ℝ) (τ : ℕ) (zstar : ℝ) : Prop :=
  zstar = recMap a b c τ zstar zstar

/-- `z⋆` is **Lyapunov stable** for nonnegative initial histories: for every
`ε > 0` there is `δ > 0` such that every solution whose initial segment
`(z_0, …, z_{τ-1})` is nonnegative and within `δ` of `z⋆` stays within `ε`
of `z⋆` for all `t`. -/
def IsStable (a b c : ℝ) (τ : ℕ) (zstar : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : ℕ → ℝ, IsSolution a b c τ z →
    (∀ i, i < τ → 0 ≤ z i) → (∀ i, i < τ → |z i - zstar| < δ) →
    ∀ t, |z t - zstar| < ε

/-- **Critical delay in the delayed Beverton–Holt recurrence** (Streipert and
Wolkowicz, arXiv:2010.04378). For `a, b, c > 0`, with `τ_c`, `H`, equilibria and
solutions as above and `τ ≥ 1`:

1. (Equilibria) If `τ ≥ ⌈τ_c⌉`, `0` is an equilibrium and the only nonnegative
   one. If `τ < ⌈τ_c⌉`, `0` is an equilibrium and there is exactly one more
   nonnegative equilibrium, the positive `z̃₊`.
2. (Extinction) If `τ ≥ ⌈τ_c⌉`, `0` is globally asymptotically stable: Lyapunov
   stable, and every solution with nonnegative initial data converges to `0`.
3. (Persistence) If `τ < ⌈τ_c⌉`, `0` is unstable (`¬ IsStable`), while `z̃₊` is
   globally asymptotically stable: Lyapunov stable, and every solution with
   nonnegative, not identically zero initial data converges to `z̃₊`.
4. (Monotonicity) `z̃₊` strictly decreases when the delay increases, over delays
   in the persistence regime.

Sources: Streipert and Wolkowicz, arXiv:2010.04378, Section 2, Theorems 3.2,
3.6, 3.7, 3.11 and 3.14, Propositions 3.8, 3.12 and 3.13,
https://doi.org/10.48550/arXiv.2010.04378. -/
public theorem_wanted critical_delay (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) ≥ ⌈tauCrit a b⌉ →
      IsEquilibrium a b c τ 0 ∧
      ∀ zstar, 0 ≤ zstar → IsEquilibrium a b c τ zstar → zstar = 0) ∧
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) < ⌈tauCrit a b⌉ →
      IsEquilibrium a b c τ 0 ∧
      IsEquilibrium a b c τ (posEq a b c τ) ∧ 0 < posEq a b c τ ∧
      ∀ zstar, 0 ≤ zstar → IsEquilibrium a b c τ zstar →
        zstar = 0 ∨ zstar = posEq a b c τ) ∧
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) ≥ ⌈tauCrit a b⌉ →
      IsStable a b c τ 0 ∧
      ∀ z : ℕ → ℝ, IsSolution a b c τ z → (∀ i, i < τ → 0 ≤ z i) →
        Tendsto z atTop (𝓝 0)) ∧
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) < ⌈tauCrit a b⌉ →
      ¬ IsStable a b c τ 0 ∧
      IsStable a b c τ (posEq a b c τ) ∧
      ∀ z : ℕ → ℝ, IsSolution a b c τ z → (∀ i, i < τ → 0 ≤ z i) →
        (∃ i, i < τ ∧ z i ≠ 0) → Tendsto z atTop (𝓝 (posEq a b c τ))) ∧
    ∀ τ₁ τ₂ : ℕ, 1 ≤ τ₁ → τ₁ < τ₂ → (τ₂ : ℤ) < ⌈tauCrit a b⌉ →
      posEq a b c τ₂ < posEq a b c τ₁

end WantedExt.Biology.Ecology.DelayedBevertonHoltCriticalDelayWanted
