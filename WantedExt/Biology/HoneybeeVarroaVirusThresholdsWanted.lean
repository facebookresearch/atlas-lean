/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Real.Sqrt

/-!
# Mite and virus extinction thresholds in a honeybee–Varroa–virus model

Kang, Blanco, Davis, Wang and DeGrandi-Hoffman model a honeybee colony with a brood-driven Allee
effect that is parasitized by *Varroa destructor* mites, which also carry a virus. The state is
`(S_h, I_h, S_m, I_m)`: healthy and virus-infected honeybees, and virus-free and virus-carrying
mites. This file states the results of the source's Theorems 3.1, 3.2 and 3.6 that give the
thresholds for colony collapse, mite extinction, healthy-mite extinction and colony survival.

* `Params`: the model parameters; `Params.Valid`: they are positive, `ρ ∈ [0, 1]` and the four
  virus transmission rates lie in `(0, 1)`.
* `Params.field`: the vector field of the full model (7) of the source, with the convention
  `S_h I_h / (S_h + I_h) = 0` and `I_h S_m / (S_h + I_h) = 0` at `S_h + I_h = 0` that Lean's
  division gives; `Params.mfField` and `Params.allee` are the two-dimensional mite-free system (8)
  and the one-dimensional system (11).
* `Params.massThreshold` (`N*`), `Params.beeUpperThreshold` (`N̄_h^*`),
  `Params.beeLowerThreshold` (`N̲_h^*`), `Params.beeCriticalThreshold` (`N̄_h^c`) and
  `Params.healthyBeeThreshold` (`S_h^c`): the thresholds of the source, defined with real square
  roots; each statement that uses one assumes the inequalities of the source that make its
  square root real.

## Main statements

* `stateSpace_isInvariant`, `eventually_total_le`: the state space is invariant and, for large
  times, the weighted total population is at most `N*`.
* `tendsto_zero_of_collapse`, `isLocallyAsymptoticallyStableOn_zero`: for `r / (2 √K̂) < d_h`,
  every solution tends to `0`, and the extinction equilibrium is always locally stable.
* `tendsto_mites_zero`, `mfField_iff`: for `N* < d_m / α` the mites go extinct, and the dynamics
  on the mite-free set are those of the two-dimensional system.
* `tendsto_healthyMites_zero`: healthy-mite extinction and honeybee persistence.
* `tendsto_diseaseMiteFree`, `dmfField_iff`, `allee_tendsto_upper`, `allee_tendsto_zero`: colony
  survival.

## References

* Yun Kang, Krystal Blanco, Talia Davis, Ying Wang and Gloria DeGrandi-Hoffman, *Disease dynamics
  of honeybees with* Varroa destructor *as parasite and virus vector*, arXiv:1505.03742v2 (2015),
  Sections 2–3, <https://doi.org/10.48550/arXiv.1505.03742>; published in Mathematical
  Biosciences 275 (2016), 71–92, <https://doi.org/10.1016/j.mbs.2016.02.012>.
-/

@[expose] public section

namespace WantedExt.Biology.HoneybeeVarroaVirusThresholdsWanted

open Set Filter Topology
open MathlibExt.Analysis.ODE (IsForwardSolution)

/-- The parameters of the model: the maximal brood production rate `r`, the half-saturation
constant `K̂`, the relative fitness `ρ` of infected bees, the death rates `d_h`, `d_m` of bees and
mites, the additional virus-induced death rates `μ_h`, `μ_m`, the parasitism rate `α` and the
conversion efficiency `c` of mites, and the transmission rates `β_h` (bee to bee), `β̂_mh`
(mite to bee, phoretic phase, frequency dependent), `β̃_mh` (mite to bee, reproductive phase,
density dependent) and `β̂_hm` (bee to mite). -/
structure Params where
  /-- The maximal brood production rate `r`. -/
  r : ℝ
  /-- The half-saturation constant `K̂` of brood production. -/
  K : ℝ
  /-- The relative fitness `ρ` of infected bees. -/
  ρ : ℝ
  /-- The death rate `d_h` of bees. -/
  dh : ℝ
  /-- The death rate `d_m` of mites. -/
  dm : ℝ
  /-- The additional death rate `μ_h` of infected bees. -/
  μh : ℝ
  /-- The additional death rate `μ_m` of infected mites. -/
  μm : ℝ
  /-- The parasitism rate `α` of mites. -/
  α : ℝ
  /-- The conversion efficiency `c` of parasitism into mites. -/
  c : ℝ
  /-- The virus transmission rate `β_h` between bees. -/
  βh : ℝ
  /-- The frequency-dependent transmission rate `β̂_mh` from mites to bees. -/
  βmhHat : ℝ
  /-- The density-dependent transmission rate `β̃_mh` from mites to bees. -/
  βmhTilde : ℝ
  /-- The transmission rate `β̂_hm` from bees to mites. -/
  βhmHat : ℝ

namespace Params

variable (P : Params)

/-- The parameters are admissible: `r, K̂, d_h, d_m, μ_h, μ_m, α, c > 0`, `ρ ∈ [0, 1]` and the
four transmission rates lie in `(0, 1)`. -/
def Valid : Prop :=
  0 < P.r ∧ 0 < P.K ∧ 0 ≤ P.ρ ∧ P.ρ ≤ 1 ∧ 0 < P.dh ∧ 0 < P.dm ∧ 0 < P.μh ∧ 0 < P.μm ∧
    0 < P.α ∧ 0 < P.c ∧ (0 < P.βh ∧ P.βh < 1) ∧ (0 < P.βmhHat ∧ P.βmhHat < 1) ∧
    (0 < P.βmhTilde ∧ P.βmhTilde < 1) ∧ (0 < P.βhmHat ∧ P.βhmHat < 1)

/-- **The full model** for `x = (S_h, I_h, S_m, I_m)`:

`S_h' = r (S_h + ρ I_h)² / (K̂ + (S_h + ρ I_h)²) - d_h S_h - β_h S_h I_h / (S_h + I_h)`
`  - β̂_mh S_h I_m / (S_h + I_h) - β̃_mh S_h I_m - α S_h (S_m + I_m)`,
`I_h' = S_h [β_h I_h / (S_h + I_h) + β̂_mh I_m / (S_h + I_h) + β̃_mh I_m]`
`  - α I_h (S_m + I_m) - (d_h + μ_h) I_h`,
`S_m' = S_m [c α S_h - β̂_hm I_h / (S_h + I_h) - d_m]`,
`I_m' = c α [I_h (S_m + I_m) + S_h I_m] + β̂_hm I_h S_m / (S_h + I_h) - (d_m + μ_m) I_m`.

At `S_h + I_h = 0` the frequency-dependent terms are `0`, as in the source. -/
noncomputable def field (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![P.r * (x 0 + P.ρ * x 1) ^ 2 / (P.K + (x 0 + P.ρ * x 1) ^ 2) - P.dh * x 0 -
      P.βh * x 0 * x 1 / (x 0 + x 1) - P.βmhHat * x 0 * x 3 / (x 0 + x 1) -
      P.βmhTilde * x 0 * x 3 - P.α * x 0 * (x 2 + x 3),
    x 0 * (P.βh * x 1 / (x 0 + x 1) + P.βmhHat * x 3 / (x 0 + x 1) + P.βmhTilde * x 3) -
      P.α * x 1 * (x 2 + x 3) - (P.dh + P.μh) * x 1,
    x 2 * (P.c * P.α * x 0 - P.βhmHat * x 1 / (x 0 + x 1) - P.dm),
    P.c * P.α * (x 1 * (x 2 + x 3) + x 0 * x 3) + P.βhmHat * x 1 * x 2 / (x 0 + x 1) -
      (P.dm + P.μm) * x 3]

/-- **The mite-free system** (8) for `y = (S_h, I_h)`:

`S_h' = r (S_h + ρ I_h)² / (K̂ + (S_h + ρ I_h)²) - d_h S_h - β_h S_h I_h / (S_h + I_h)`,
`I_h' = β_h S_h I_h / (S_h + I_h) - (d_h + μ_h) I_h`. -/
noncomputable def mfField (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.r * (y 0 + P.ρ * y 1) ^ 2 / (P.K + (y 0 + P.ρ * y 1) ^ 2) - P.dh * y 0 -
      P.βh * y 0 * y 1 / (y 0 + y 1),
    P.βh * y 0 * y 1 / (y 0 + y 1) - (P.dh + P.μh) * y 1]

/-- **The one-dimensional system** (11): `s' = r s² / (K̂ + s²) - d_h s`. -/
noncomputable def allee (s : ℝ) : ℝ := P.r * s ^ 2 / (P.K + s ^ 2) - P.dh * s

/-- The smaller of the two death rates, `d = min {d_h, d_m}`. -/
noncomputable def dMin : ℝ := min P.dh P.dm

/-- The threshold `N* = c (r / d + √((r / d)² - 4 K̂)) / 2` with `d = min {d_h, d_m}`: the upper
bound of the weighted total population `c (S_h + I_h) + (S_m + I_m)`. -/
noncomputable def massThreshold : ℝ :=
  P.c * (P.r / P.dMin + Real.sqrt ((P.r / P.dMin) ^ 2 - 4 * P.K)) / 2

/-- The threshold `N̄_h^* = (r / d_h + √((r / d_h)² - 4 K̂)) / 2`: the upper bound of the bee
population. -/
noncomputable def beeUpperThreshold : ℝ :=
  (P.r / P.dh + Real.sqrt ((P.r / P.dh) ^ 2 - 4 * P.K)) / 2

/-- The threshold `N̄_h^c = (r / d_h - √((r / d_h)² - 4 K̂)) / 2`: the unstable equilibrium of the
one-dimensional system (11). -/
noncomputable def beeCriticalThreshold : ℝ :=
  (P.r / P.dh - Real.sqrt ((P.r / P.dh) ^ 2 - 4 * P.K)) / 2

/-- The threshold `N̲_h^* = (r / D + √((r / D)² - 4 K̂ / ρ²)) / 2` with
`D = d_h + μ_h + α N*`: the lower bound of the bee population. -/
noncomputable def beeLowerThreshold : ℝ :=
  (P.r / (P.dh + P.μh + P.α * P.massThreshold) +
    Real.sqrt ((P.r / (P.dh + P.μh + P.α * P.massThreshold)) ^ 2 - 4 * P.K / P.ρ ^ 2)) / 2

/-- The denominator `D' = d_h + β_h + β̂_mh N* / N̲_h^* + (β̃_mh + α) (N* - c N̲_h^*)` that
enters the threshold `S_h^c`. -/
noncomputable def healthyBeeRate : ℝ :=
  P.dh + P.βh + P.βmhHat * P.massThreshold / P.beeLowerThreshold +
    (P.βmhTilde + P.α) * (P.massThreshold - P.c * P.beeLowerThreshold)

/-- The threshold `S_h^c = (r / D' - √((r / D')² - 4 K̂)) / 2` of healthy bees, with `D'` the
rate `Params.healthyBeeRate`. -/
noncomputable def healthyBeeThreshold : ℝ :=
  (P.r / P.healthyBeeRate - Real.sqrt ((P.r / P.healthyBeeRate) ^ 2 - 4 * P.K)) / 2

/-- The basic reproduction number `ℛ₀^V = β_h / (d_h + μ_h)` of the virus among bees. -/
noncomputable def virusReproductionNumber : ℝ := P.βh / (P.dh + P.μh)

end Params

/-- The state space `X` of the source: all four coordinates are nonnegative, there are bees
(`S_h + I_h > 0`) and there are mites (`S_m + I_m > 0`). -/
def stateSpace : Set (Fin 4 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ 0 < x 0 + x 1 ∧ 0 < x 2 + x 3}

/-- **Local asymptotic stability relative to a set** `A`: for every `ε > 0` there is `r > 0`
such that every forward solution that starts in `A` within `r` of `xs` stays within `ε` of it, and
every forward solution that starts in `A` close enough to `xs` converges to it. -/
def IsLocallyAsymptoticallyStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (A : Set E) (xs : E) : Prop :=
  (∀ ε > 0, ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ A → ‖x 0 - xs‖ < r →
    ∀ t, 0 ≤ t → ‖x t - xs‖ < ε) ∧
  ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ A → ‖x 0 - xs‖ < r →
    Tendsto x atTop (𝓝 xs)

/-- **Invariance of the state space.** For admissible parameters with `r / d > 2 √K̂`
(`d = min {d_h, d_m}`), every forward solution of the full model that starts in the state space
`X` stays in it.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.1. -/
theorem_wanted stateSpace_isInvariant (P : Params) (hP : P.Valid)
    (h : 2 * Real.sqrt P.K < P.r / P.dMin) :
    ∀ x : ℝ → Fin 4 → ℝ, IsForwardSolution P.field x → x 0 ∈ stateSpace →
      ∀ t, 0 ≤ t → x t ∈ stateSpace

/-- **Bound on the total population.** For admissible parameters with `r / d > 2 √K̂`, every
forward solution of the full model that starts in the state space is eventually below `N* + ε` for
every `ε > 0` in the weighted total population `c (S_h + I_h) + (S_m + I_m)`: the system is
attracted to the compact set where this total is at most `N*`.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.1. -/
theorem_wanted eventually_total_le (P : Params) (hP : P.Valid)
    (h : 2 * Real.sqrt P.K < P.r / P.dMin) :
    ∀ x : ℝ → Fin 4 → ℝ, IsForwardSolution P.field x → x 0 ∈ stateSpace →
      ∀ ε > 0, ∀ᶠ t in atTop,
        P.c * (x t 0 + x t 1) + (x t 2 + x t 3) ≤ P.massThreshold + ε

/-- **Colony collapse.** For admissible parameters with `r / (2 √K̂) < d_h`, every forward
solution of the full model that starts in the state space tends to `0`.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.1, last item. -/
theorem_wanted tendsto_zero_of_collapse (P : Params) (hP : P.Valid)
    (h : P.r / (2 * Real.sqrt P.K) < P.dh) :
    ∀ x : ℝ → Fin 4 → ℝ, IsForwardSolution P.field x → x 0 ∈ stateSpace →
      Tendsto x atTop (𝓝 0)

/-- **Local stability of the extinction equilibrium.** For admissible parameters, the extinction
equilibrium `(0, 0, 0, 0)` is locally asymptotically stable relative to the state space `X`.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.1, last item. -/
theorem_wanted isLocallyAsymptoticallyStableOn_zero (P : Params) (hP : P.Valid) :
    IsLocallyAsymptoticallyStableOn P.field stateSpace 0

/-- **Mite extinction.** For admissible parameters with `r / d > 2 √K̂` and `N* < d_m / α`, the
mite population `S_m + I_m` of every forward solution of the full model that starts in the state
space tends to `0`: the system is attracted to the mite-free set.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.2, first item, which does not print
`r / d > 2 √K̂`; its proof uses the bound `N*` of Theorem 3.1, which assumes it. -/
theorem_wanted tendsto_mites_zero (P : Params) (hP : P.Valid)
    (hN : 2 * Real.sqrt P.K < P.r / P.dMin) (h : P.massThreshold < P.dm / P.α) :
    ∀ x : ℝ → Fin 4 → ℝ, IsForwardSolution P.field x → x 0 ∈ stateSpace →
      Tendsto (fun t => x t 2 + x t 3) atTop (𝓝 0)

/-- **Dynamics on the mite-free set.** On the mite-free set the full model is the
two-dimensional system (8): a curve `x` with `S_m = I_m = 0` solves the full model for `t ≥ 0`
if and only if `(S_h, I_h)` solves the mite-free system for `t ≥ 0`.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.2, first item, Eq. (8). -/
theorem_wanted mfField_iff (P : Params) :
    ∀ x : ℝ → Fin 4 → ℝ, (∀ t, x t 2 = 0 ∧ x t 3 = 0) →
      (IsForwardSolution P.field x ↔
        IsForwardSolution P.mfField (fun t => ![x t 0, x t 1]))

/-- **Healthy-mite extinction with honeybee persistence.** For admissible parameters with
`ρ > 0`, `r / (2 √K̂) > d_h`, `N̄_h^* < d_m / (α c)`, `r / (2 √K̂) > (d_h + μ_h + α N*) / ρ` and
`r / (2 √K̂) > D'` (the denominator of `S_h^c`, `Params.healthyBeeRate`), every forward solution of
the full model that starts in the state space with `S_h(0) > S_h^c` has a healthy-mite population
`S_m` that tends to `0`, while the total honeybee population `S_h + I_h` stays above a positive
constant for all large times. The last two inequalities make `N*`, `N̲_h^*` and `S_h^c` real;
Theorem 3.2 does not print them, and its proof takes the persistence of the bees from the
persistence statement of Theorem 3.1, which assumes them.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.2, second item, and Theorem 3.1, first and
second items. -/
theorem_wanted tendsto_healthyMites_zero (P : Params) (hP : P.Valid) (hρ : 0 < P.ρ)
    (hr : P.dh < P.r / (2 * Real.sqrt P.K))
    (hL : (P.dh + P.μh + P.α * P.massThreshold) / P.ρ < P.r / (2 * Real.sqrt P.K))
    (hS : P.healthyBeeRate < P.r / (2 * Real.sqrt P.K))
    (h : P.beeUpperThreshold < P.dm / (P.α * P.c)) :
    ∀ x : ℝ → Fin 4 → ℝ, IsForwardSolution P.field x → x 0 ∈ stateSpace →
      P.healthyBeeThreshold < x 0 0 →
        Tendsto (fun t => x t 2) atTop (𝓝 0) ∧
          ∃ δ > 0, ∀ᶠ t in atTop, δ ≤ x t 0 + x t 1

/-- **Colony survival: convergence to the disease- and mite-free set.** For admissible parameters
with `r / (2 √K̂) > d_h`, `N* < d_m / α` and `ℛ₀^V < 1`, the virus-free mites, infected bees and
infected mites of every forward solution of the full model that starts in the state space tend
to `0`: the system converges to the disease- and mite-free set.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.6. -/
theorem_wanted tendsto_diseaseMiteFree (P : Params) (hP : P.Valid)
    (hr : P.dh < P.r / (2 * Real.sqrt P.K))
    (h : P.massThreshold < P.dm / P.α) (hV : P.virusReproductionNumber < 1) :
    ∀ x : ℝ → Fin 4 → ℝ, IsForwardSolution P.field x → x 0 ∈ stateSpace →
      Tendsto (fun t => x t 2 + x t 1 + x t 3) atTop (𝓝 0)

/-- **Dynamics on the disease- and mite-free set.** On the disease- and mite-free set the full
model is the one-dimensional system (11): a curve `x` with `I_h = S_m = I_m = 0` solves the full
model for `t ≥ 0` if and only if `S_h` solves `s' = r s² / (K̂ + s²) - d_h s` for `t ≥ 0`.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.6, Eq. (11). -/
theorem_wanted dmfField_iff (P : Params) :
    ∀ x : ℝ → Fin 4 → ℝ, (∀ t, x t 1 = 0 ∧ x t 2 = 0 ∧ x t 3 = 0) →
      (IsForwardSolution P.field x ↔ IsForwardSolution P.allee (fun t => x t 0))

/-- **Allee dichotomy above the threshold.** For admissible parameters with
`r / (2 √K̂) > d_h`, every solution `s` of `s' = r s² / (K̂ + s²) - d_h s` on `t ≥ 0` with
`s(0) > N̄_h^c` tends to `N̄_h^*`.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.6, Eq. (11). -/
theorem_wanted allee_tendsto_upper (P : Params) (hP : P.Valid)
    (hr : P.dh < P.r / (2 * Real.sqrt P.K)) :
    ∀ s : ℝ → ℝ, IsForwardSolution P.allee s → P.beeCriticalThreshold < s 0 →
      Tendsto s atTop (𝓝 P.beeUpperThreshold)

/-- **Allee dichotomy below the threshold.** For admissible parameters with
`r / (2 √K̂) > d_h`, every solution `s` of `s' = r s² / (K̂ + s²) - d_h s` on `t ≥ 0` with
`0 ≤ s(0) < N̄_h^c` tends to `0`.

Source: Kang et al., arXiv:1505.03742v2, Theorem 3.6, Eq. (11). -/
theorem_wanted allee_tendsto_zero (P : Params) (hP : P.Valid)
    (hr : P.dh < P.r / (2 * Real.sqrt P.K)) :
    ∀ s : ℝ → ℝ, IsForwardSolution P.allee s → 0 ≤ s 0 → s 0 < P.beeCriticalThreshold →
      Tendsto s atTop (𝓝 0)

end WantedExt.Biology.HoneybeeVarroaVirusThresholdsWanted
