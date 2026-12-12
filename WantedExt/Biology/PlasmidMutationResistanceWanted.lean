/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Wanted: invasion thresholds for mutation- and plasmid-mediated resistance

Within a host, a nutrient `B` feeds four bacterial strains: sensitive (`s`), resistant by
mutation (`m`), resistant by plasmid (`p`), and both (`m.p`). The strains mutate on division,
plasmid-bearing strains lose the plasmid on division, and plasmids pass by conjugation at the
Beddington–DeAngelis rate `H(N) (N_p + N_{m.p})` (`Params.field`). With the growth thresholds
`T_j` (`Params.growthThreshold`) and the effective reproduction numbers `R_j`
(`Params.reproductionNumber`), the statement `Params.invasion_thresholds` gives well-posedness,
the local stability of the bacteria-free state when `max R_j < 1` and its instability when
`max R_j > 1`, its global stability when `max T_j < 1`, and uniform persistence when
`min T_j > 1`, for small mutation probabilities and conjugation flux.

## References

* R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, *Within-host bacterial growth dynamics with
  both mutation and horizontal gene transfer*, arXiv:2003.03083v1 (2020), system (2.2),
  Theorem 3.1, Lemma 3.2 and Theorem 3.3.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.PlasmidMutationResistanceWanted

/-- **Parameters of the within-host model with mutation and plasmid transfer.** Strains are
indexed by `Fin 4`: `0` sensitive (`s`), `1` resistant by mutation (`m`), `2` resistant by
plasmid (`p`) and `3` both (`m.p`). The nutrient supply `Λ > 0` (`supply`) and washout `d > 0`
(`washout`); for each strain `j` the consumption rate `β_j ≥ 0`, the yield `τ_j ≥ 0`, the death
rate `d_j > 0` and the mutation probability `ε_j ∈ (0, 1)`; the plasmid-loss probability
`θ ∈ (0, 1)`; the conjugation flux `α > 0`; and the constants `(a_H, b_H)` of
`H(N) = α / (a_H + b_H N)`, equal to `(1, 0)` (density-dependent), `(0, 1)`
(frequency-dependent) or both positive (mixed).

Source: R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, arXiv:2003.03083v1 (2020), Section 2,
system (2.2) and its assumptions. -/
structure Params where
  /-- The nutrient supply `Λ`. -/
  supply : ℝ
  /-- The nutrient washout rate `d`. -/
  washout : ℝ
  /-- The nutrient consumption rates `β_j`. -/
  β : Fin 4 → ℝ
  /-- The growth conversion factors `τ_j`. -/
  τ : Fin 4 → ℝ
  /-- The death rates `d_j` of the strains. -/
  death : Fin 4 → ℝ
  /-- The mutation probabilities `ε_j` on division. -/
  ε : Fin 4 → ℝ
  /-- The probability `θ` of plasmid loss on division. -/
  θ : ℝ
  /-- The flux rate `α` of horizontal gene transfer. -/
  α : ℝ
  /-- The constant `a_H` of the Beddington–DeAngelis function. -/
  aH : ℝ
  /-- The coefficient `b_H` of the Beddington–DeAngelis function. -/
  bH : ℝ
  supply_pos : 0 < supply
  washout_pos : 0 < washout
  β_nonneg : ∀ j, 0 ≤ β j
  τ_nonneg : ∀ j, 0 ≤ τ j
  death_pos : ∀ j, 0 < death j
  ε_mem : ∀ j, ε j ∈ Set.Ioo 0 1
  θ_mem : θ ∈ Set.Ioo 0 1
  α_pos : 0 < α
  aH_bH : (aH = 1 ∧ bH = 0) ∨ (aH = 0 ∧ bH = 1) ∨ (0 < aH ∧ 0 < bH)

namespace Params

variable (P : Params)

/-- **Conjugation rate.** `H(N) = α / (a_H + b_H N)`, with Lean's convention `x / 0 = 0` (so
`H(0) = 0` in the frequency-dependent case).

Source: R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, arXiv:2003.03083v1 (2020), Section 2. -/
noncomputable def conjugationRate (N : ℝ) : ℝ := P.α / (P.aH + P.bH * N)

/-- **The within-host model with mutation and plasmid transfer.** The right-hand side at the
state `x = (B, N_s, N_m, N_p, N_{m.p})` (`x 0 = B`, `x 1 = N_s`, `x 2 = N_m`, `x 3 = N_p`,
`x 4 = N_{m.p}`), with `N = N_s + N_m + N_p + N_{m.p}`, `H = conjugationRate`, and strain
parameters indexed as in `Params`:

`B' = Λ - d B - B Σ_j β_j N_j`,
`N_s' = τ_s β_s (1 - ε_s) B N_s - d_s N_s + ε_m τ_m β_m B N_m + θ τ_p β_p B N_p
  - H(N) N_s (N_p + N_{m.p})`,
`N_m' = τ_m β_m (1 - ε_m) B N_m - d_m N_m + ε_s τ_s β_s B N_s + θ τ_{m.p} β_{m.p} B N_{m.p}
  - H(N) N_m (N_p + N_{m.p})`,
`N_p' = τ_p β_p (1 - θ)(1 - ε_p) B N_p - d_p N_p + ε_{m.p} (1 - θ) τ_{m.p} β_{m.p} B N_{m.p}
  + H(N) N_s (N_p + N_{m.p})`,
`N_{m.p}' = τ_{m.p} β_{m.p} (1 - θ)(1 - ε_{m.p}) B N_{m.p} - d_{m.p} N_{m.p}
  + ε_p (1 - θ) τ_p β_p B N_p + H(N) N_m (N_p + N_{m.p})`.

Source: R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, arXiv:2003.03083v1 (2020),
system (2.2). -/
noncomputable def field (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let N := x 1 + x 2 + x 3 + x 4
  let h := P.conjugationRate N * (x 3 + x 4)
  ![P.supply - P.washout * x 0 -
      x 0 * (P.β 0 * x 1 + P.β 1 * x 2 + P.β 2 * x 3 + P.β 3 * x 4),
    P.τ 0 * P.β 0 * (1 - P.ε 0) * x 0 * x 1 - P.death 0 * x 1 +
      P.ε 1 * P.τ 1 * P.β 1 * x 0 * x 2 + P.θ * P.τ 2 * P.β 2 * x 0 * x 3 - h * x 1,
    P.τ 1 * P.β 1 * (1 - P.ε 1) * x 0 * x 2 - P.death 1 * x 2 +
      P.ε 0 * P.τ 0 * P.β 0 * x 0 * x 1 + P.θ * P.τ 3 * P.β 3 * x 0 * x 4 - h * x 2,
    P.τ 2 * P.β 2 * (1 - P.θ) * (1 - P.ε 2) * x 0 * x 3 - P.death 2 * x 3 +
      P.ε 3 * (1 - P.θ) * P.τ 3 * P.β 3 * x 0 * x 4 + h * x 1,
    P.τ 3 * P.β 3 * (1 - P.θ) * (1 - P.ε 3) * x 0 * x 4 - P.death 3 * x 4 +
      P.ε 2 * (1 - P.θ) * P.τ 2 * P.β 2 * x 0 * x 3 + h * x 2]

/-- **Bacteria-free nutrient level.** `B₀ = Λ / d`. -/
noncomputable def bacteriaFreeLevel : ℝ := P.supply / P.washout

/-- **The bacteria-free state.** `E⁰ = (B₀, 0, 0, 0, 0)`. -/
noncomputable def bacteriaFreeState : Fin 5 → ℝ := ![P.bacteriaFreeLevel, 0, 0, 0, 0]

/-- **Growth thresholds.** `T_j = B₀ τ_j β_j / d_j`, the threshold for growth of strain `j` in
a bacteria-free environment.

Source: R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, arXiv:2003.03083v1 (2020),
Equation (3.6). -/
noncomputable def growthThreshold (j : Fin 4) : ℝ :=
  P.bacteriaFreeLevel * P.τ j * P.β j / P.death j

/-- **Effective reproduction numbers.** `R_s = T_s (1 - ε_s)`, `R_m = T_m (1 - ε_m)`,
`R_p = T_p (1 - ε_p)(1 - θ)` and `R_{m.p} = T_{m.p} (1 - ε_{m.p})(1 - θ)`.

Source: R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, arXiv:2003.03083v1 (2020),
Equation (3.7). -/
noncomputable def reproductionNumber (j : Fin 4) : ℝ :=
  P.growthThreshold j * (1 - P.ε j) * (if j = 0 ∨ j = 1 then 1 else 1 - P.θ)

/-- **The nonnegative orthant.** The states with every coordinate nonnegative. -/
def orthant : Set (Fin 5 → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- **The bacteria-free boundary.** The nonnegative states without bacteria,
`N_s = N_m = N_p = N_{m.p} = 0`. -/
def bacteriaFree : Set (Fin 5 → ℝ) := {x | x ∈ orthant ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0}

/-- **Nonnegative forward solution.** A curve that solves the model at every time `t ≥ 0` and
stays in the nonnegative orthant, the state space of the source (Theorem 3.1). -/
def IsNonnegSolution (x : ℝ → Fin 5 → ℝ) : Prop :=
  MathlibExt.Analysis.ODE.IsForwardSolution P.field x ∧ ∀ t, 0 ≤ t → x t ∈ orthant

/-- **Lyapunov stability on the nonnegative orthant.** For every `κ > 0` there is `r > 0` such
that every nonnegative forward solution of the model starting within `r` of `xs` stays within
`κ` of `xs` for all `t ≥ 0` (sup norm on `ℝ⁵`).

Source: R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, arXiv:2003.03083v1 (2020),
Theorem 3.3, for the semiflow of Theorem 3.1 on the nonnegative orthant. -/
def IsStable (xs : Fin 5 → ℝ) : Prop :=
  ∀ κ > 0, ∃ r > 0, ∀ x : ℝ → Fin 5 → ℝ, P.IsNonnegSolution x →
    ‖x 0 - xs‖ < r → ∀ t, 0 ≤ t → ‖x t - xs‖ < κ

/-- **Invasion thresholds for mutation- and plasmid-mediated resistance.** For the model
`Params.field`, with `B₀ = Λ / d`, `T_j = B₀ τ_j β_j / d_j`, the effective reproduction
numbers `R_s = T_s (1 - ε_s)`, `R_m = T_m (1 - ε_m)`, `R_p = T_p (1 - ε_p)(1 - θ)` and
`R_{m.p} = T_{m.p} (1 - ε_{m.p})(1 - θ)`, `T* = max_j T_j` and `R* = max_j R_j`, and
nonnegative forward solutions (`IsNonnegSolution`: solutions at every `t ≥ 0` that stay in the
nonnegative orthant, the source's state space):

* (well-posedness) every nonnegative initial state starts a nonnegative forward solution, and
  only one; every nonnegative forward solution is bounded; and the bacteria-free states and the
  states with `N > 0` are positively invariant;
* (thresholds) for all values of `Λ, d, β_j, τ_j, d_j, θ, a_H, b_H` there are `ε̄ > 0` and
  `ᾱ > 0` such that, whenever every `ε_j < ε̄` and `α < ᾱ`:
  * if `a_H > 0` (density-dependent or mixed transfer), the bacteria-free state
    `E⁰ = (B₀, 0, 0, 0, 0)` is locally asymptotically stable (on the nonnegative orthant) if
    `R* < 1`; and `E⁰` is unstable if `R* > 1`;
  * `E⁰` is globally asymptotically stable for nonnegative initial states if `T* < 1`;
  * if `min_j T_j > 1`, the model is uniformly persistent: there is `δ > 0` such that every
    nonnegative forward solution with `N > 0` initially satisfies
    `liminf_{t → ∞} dist(E(t), ∂X₀) ≥ δ`, where `∂X₀` is the set of bacteria-free nonnegative
    states (in the sense that `dist(E(t), ∂X₀) ≥ δ'` for all large `t`, for every `δ' < δ`).

The source assumes small mutation probabilities in Theorem 3.3 and a small flux `α`
throughout (Section 2). The source does not prove the local stability for frequency-dependent
transfer (`a_H = 0`): the transfer term is then of first order at `E⁰`, its linearization (B.1)
leaves it out, and the claim fails near `(1 - θ) T_p = 1`; it is stated here for `a_H > 0`. The
source does not prove the local stability when both strains of one group are at threshold
(`T_s = T_m = 1`, or `(1 - θ) T_p = (1 - θ) T_{m.p} = 1`): `R* < 1` there for every `ε > 0`, but
the Jacobian at `E⁰` has the eigenvalue `0`, and its Claim B.1 argues through that Jacobian.
The source's boundary set `∂X₀` is the bacteria-free part of a bounded absorbing region; the
distance here is to all bacteria-free nonnegative states.

Source: R. Djidjou-Demasse, S. Alizon and M. T. Sofonea, *Within-host bacterial growth dynamics
with both mutation and horizontal gene transfer*, arXiv:2003.03083v1 (2020), Theorem 3.1,
Lemma 3.2 and Theorem 3.3. -/
theorem_wanted invasion_thresholds :
    (∀ P : Params, ∀ x₀ ∈ orthant, ∃ x : ℝ → Fin 5 → ℝ, P.IsNonnegSolution x ∧ x 0 = x₀) ∧
    (∀ P : Params, ∀ x y : ℝ → Fin 5 → ℝ, P.IsNonnegSolution x → P.IsNonnegSolution y →
      x 0 = y 0 → ∀ t, 0 ≤ t → x t = y t) ∧
    (∀ P : Params, ∀ x : ℝ → Fin 5 → ℝ, P.IsNonnegSolution x →
      (∃ M, ∀ t, 0 ≤ t → ‖x t‖ ≤ M) ∧
      (x 0 ∈ bacteriaFree → ∀ t, 0 ≤ t → x t ∈ bacteriaFree) ∧
      (0 < x 0 1 + x 0 2 + x 0 3 + x 0 4 → ∀ t, 0 ≤ t → 0 < x t 1 + x t 2 + x t 3 + x t 4)) ∧
    ∀ (Λ d : ℝ) (β τ dj : Fin 4 → ℝ) (θ aH bH : ℝ), ∃ ε₀ > 0, ∃ α₀ > 0, ∀ P : Params,
      P.supply = Λ → P.washout = d → P.β = β → P.τ = τ → P.death = dj → P.θ = θ →
      P.aH = aH → P.bH = bH → (∀ j, P.ε j < ε₀) → P.α < α₀ →
      (0 < P.aH → (∀ j, P.reproductionNumber j < 1) →
        P.IsStable P.bacteriaFreeState ∧ ∃ r > 0, ∀ x : ℝ → Fin 5 → ℝ, P.IsNonnegSolution x →
          ‖x 0 - P.bacteriaFreeState‖ < r → Tendsto x atTop (𝓝 P.bacteriaFreeState)) ∧
      ((∃ j, 1 < P.reproductionNumber j) → ¬ P.IsStable P.bacteriaFreeState) ∧
      ((∀ j, P.growthThreshold j < 1) →
        P.IsStable P.bacteriaFreeState ∧ ∀ x : ℝ → Fin 5 → ℝ, P.IsNonnegSolution x →
          Tendsto x atTop (𝓝 P.bacteriaFreeState)) ∧
      ((∀ j, 1 < P.growthThreshold j) → ∃ δ > 0, ∀ x : ℝ → Fin 5 → ℝ, P.IsNonnegSolution x →
        0 < x 0 1 + x 0 2 + x 0 3 + x 0 4 →
        ∀ δ' < δ, ∀ᶠ t in atTop, δ' ≤ Metric.infDist (x t) bacteriaFree)

end Params

end WantedExt.Biology.PlasmidMutationResistanceWanted
