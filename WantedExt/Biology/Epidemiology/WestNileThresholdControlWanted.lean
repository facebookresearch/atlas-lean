/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.ODE.PlanarFlowStability

/-!
# Threshold-triggered mosquito control in a West Nile virus model

Nie and Shen (2016) model the number `M` of mosquitoes and the number `I_b` of infected birds in
a bird population of constant size `N_b`. Without control (model (6)),

  `M' = μ_m M (1 - M / K_m) - δ_m M`,  `I_b' = c β_bm (1 - I_b / N_b) M - μ_b I_b`.

With control (model (2)) these equations hold while `I_b < H_b`; when the infected birds reach
the threshold `I_b = H_b`, an intervention kills a fraction `p` of the mosquitoes and removes a
fraction `q` of the infected birds: `M ↦ (1 - p) M`, `I_b ↦ (1 - q) I_b`.

## Main definitions

* `Params`, `Params.Admissible`: the model parameters, all positive.
* `Params.field`: the vector field of the model without control.
* `Params.Mstar`, `Params.Istar`: the endemic equilibrium `(M*, I_b*)`.
* `Control`, `Control.Admissible`: the threshold `H_b > 0` and the fractions `p, q ∈ (0, 1)`.
* `Params.Nmq`, `Params.Nmh`: where the infected-bird isocline meets the lines
  `I_b = (1 - q) H_b` and `I_b = H_b`.
* `Params.IsControlledSolution`: solutions of the controlled model for `t ≥ 0`.
* `Params.IsOrderPeriodic`: periodic solutions of order `k`.
* `Params.IsOrbitallyAsymptoticallyStable`: orbital asymptotic stability of a solution.

## Main statement

* `threshold_control_periodic_solutions`: the global stability of the equilibria without control
  (Theorem 1) and, when `H_b < I_b*`, the positivity of solutions, the existence of an order-1
  periodic solution, and the uniqueness and orbital asymptotic stability of the periodic solution
  under each of two conditions (Theorems 2, 3, 5 and 6).

## References

* L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model from
  mosquitoes to birds*, arXiv:1604.08007v1 (2016), https://doi.org/10.48550/arXiv.1604.08007;
  published as *A state-dependent control against transmission of West Nile virus from mosquitoes
  to birds*, Nonlinear Dynamics 96(1) (2019) 751–763, https://doi.org/10.1007/s11071-019-04819-8.
  Statement, model and definition numbers here are those of the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.WestNileThresholdControlWanted

open Filter Metric Set Topology
open MathlibExt.Analysis.ODE.PlanarFlowStability

/-- **West Nile virus model: parameters.** The per capita birth rate `μ_m` and the natural death
rate `δ_m` of mosquitoes, the carrying capacity `K_m` of mosquitoes, the biting rate `c` of
mosquitoes, the transmission probability `β_bm` from mosquitoes to birds, the constant total bird
population `N_b`, and the recruitment and death rate `μ_b` of birds.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, model (2) and Table 1. -/
structure Params where
  /-- Per capita birth rate of mosquitoes. -/
  μm : ℝ
  /-- Natural death rate of mosquitoes. -/
  δm : ℝ
  /-- Carrying capacity of mosquitoes. -/
  Km : ℝ
  /-- Biting rate of mosquitoes. -/
  c : ℝ
  /-- Transmission probability from mosquitoes to birds. -/
  βbm : ℝ
  /-- Total bird population. -/
  Nb : ℝ
  /-- Recruitment and death rate of birds. -/
  μb : ℝ

namespace Params

variable (P : Params)

/-- **West Nile virus model: standing assumptions.** All parameters are positive:
`μ_m, δ_m, K_m, c, β_bm, N_b, μ_b > 0`.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, Table 1. -/
structure Admissible : Prop where
  μm_pos : 0 < P.μm
  δm_pos : 0 < P.δm
  Km_pos : 0 < P.Km
  c_pos : 0 < P.c
  βbm_pos : 0 < P.βbm
  Nb_pos : 0 < P.Nb
  μb_pos : 0 < P.μb

/-- **West Nile virus model: vector field without control.** At a state `z = (M, I_b)`, with `M`
the number of mosquitoes and `I_b` the number of infected birds, the right-hand side of model (6),
`(μ_m M (1 - M / K_m) - δ_m M, c β_bm (1 - I_b / N_b) M - μ_b I_b)`. Model (2) follows it between
interventions.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 3, model (6). -/
noncomputable def field (z : ℝ × ℝ) : ℝ × ℝ :=
  (P.μm * z.1 * (1 - z.1 / P.Km) - P.δm * z.1,
    P.c * P.βbm * (1 - z.2 / P.Nb) * z.1 - P.μb * z.2)

/-- **West Nile virus model: mosquitoes at the endemic equilibrium.**
`M* = K_m (μ_m - δ_m) / μ_m`.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 3, after model (6). -/
noncomputable def Mstar : ℝ := P.Km * (P.μm - P.δm) / P.μm

/-- **West Nile virus model: infected birds at the endemic equilibrium.**
`I_b* = c β_bm K_m N_b (μ_m - δ_m) / (c β_bm K_m (μ_m - δ_m) + μ_m μ_b N_b)`.

The source prints the numerator with a lowercase `k_m`; solving
`c β_bm (1 - I_b / N_b) M* = μ_b I_b` with `M* = K_m (μ_m - δ_m) / μ_m` (`Params.Mstar`) shows
that it is the carrying capacity `K_m`.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 3, after model (6). -/
noncomputable def Istar : ℝ :=
  P.c * P.βbm * P.Km * P.Nb * (P.μm - P.δm) /
    (P.c * P.βbm * P.Km * (P.μm - P.δm) + P.μm * P.μb * P.Nb)

end Params

/-- **West Nile virus model: the closed first quadrant** `{(M, I_b) : M ≥ 0, I_b ≥ 0}`, the
region where the source considers the model.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, after (3). -/
def closedQuadrant : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

/-- **West Nile virus model: states with mosquitoes,** `{(M, I_b) : M > 0, I_b ≥ 0}`: the closed
first quadrant (`closedQuadrant`) without the axis `M = 0`. -/
def mosquitoRegion : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 ≤ z.2}

/-- **Threshold control: parameters.** The number `H_b` of infected birds at which an
intervention takes place, the fraction `p` of mosquitoes it kills and the fraction `q` of infected
birds it removes.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, model (2). -/
structure Control where
  /-- Threshold number of infected birds that triggers an intervention. -/
  H : ℝ
  /-- Fraction of mosquitoes killed by an intervention. -/
  p : ℝ
  /-- Fraction of infected birds removed by an intervention. -/
  q : ℝ

/-- **Threshold control: standing assumptions.** The threshold is positive, `H_b > 0`, and the
fractions lie in the open unit interval, `p, q ∈ (0, 1)`.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, model (2) and Table 1, and
Section 4, Theorem 3. -/
structure Control.Admissible (C : Control) : Prop where
  H_pos : 0 < C.H
  p_pos : 0 < C.p
  p_lt_one : C.p < 1
  q_pos : 0 < C.q
  q_lt_one : C.q < 1

namespace Params

variable (P : Params)

/-- **Threshold control: the isocline point on the phase set.**
`N_mq = μ_b N_b (1 - q) H_b / (c β_bm (N_b - (1 - q) H_b))`, the number of mosquitoes at which
the infected-bird isocline `c β_bm (1 - I_b / N_b) M = μ_b I_b` meets the line
`I_b = (1 - q) H_b`.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 4, first paragraph. -/
noncomputable def Nmq (C : Control) : ℝ :=
  P.μb * P.Nb * (1 - C.q) * C.H / (P.c * P.βbm * (P.Nb - (1 - C.q) * C.H))

/-- **Threshold control: the isocline point on the impulse set.**
`N_mh = μ_b N_b H_b / (c β_bm (N_b - H_b))`, the number of mosquitoes at which the infected-bird
isocline `c β_bm (1 - I_b / N_b) M = μ_b I_b` meets the line `I_b = H_b`.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 4, first paragraph. -/
noncomputable def Nmh (C : Control) : ℝ :=
  P.μb * P.Nb * C.H / (P.c * P.βbm * (P.Nb - C.H))

/-- **Threshold control: solutions.** `z = (M, I_b) : ℝ → ℝ × ℝ` solves model (2) for `t ≥ 0`:

* `I_b(t) ≤ H_b` for every `t ≥ 0`;
* at every `t ≥ 0` with `I_b(t) < H_b`, `z` has derivative `field (z t)` (`Params.field`) within
  `[0, ∞)`, a two-sided derivative when `t > 0`;
* at every `t ≥ 0` with `I_b(t) = H_b` an intervention takes place: `z` is continuous from the
  left at `t` when `t > 0`, and its right limit at `t` is `((1 - p) M(t), (1 - q) I_b(t))`.

At an intervention time the value of `z` is the state just before the intervention (the
left-continuous representative); the initial state may itself lie on the threshold. Model (2)
prescribes the dynamics only where `I_b ≤ H_b`, and the solutions stay there. Values at negative
times do not enter.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, model (2). -/
structure IsControlledSolution (C : Control) (z : ℝ → ℝ × ℝ) : Prop where
  le_threshold : ∀ t, 0 ≤ t → (z t).2 ≤ C.H
  hasDerivWithinAt : ∀ t, 0 ≤ t → (z t).2 < C.H → HasDerivWithinAt z (P.field (z t)) (Ici 0) t
  continuousWithinAt : ∀ t, 0 < t → (z t).2 = C.H → ContinuousWithinAt z (Iic t) t
  tendsto_intervention : ∀ t, 0 ≤ t → (z t).2 = C.H →
    Tendsto z (𝓝[>] t) (𝓝 ((1 - C.p) * (z t).1, (1 - C.q) * (z t).2))

end Params

/-- **Periods on the positive times.** `T > 0` and `z (t + T) = z t` for every `t > 0`.
Periodicity is required only for `t > 0`: under the left-continuous convention of
`Params.IsControlledSolution`, a solution that starts at the state just after an intervention
takes that value again only as a right limit. -/
def IsPeriod (z : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ∀ t, 0 < t → z (t + T) = z t

/-- **Positive solutions.** `M(t) > 0` and `I_b(t) > 0` for every `t ≥ 0`, where
`z t = (M(t), I_b(t))`. -/
def IsPositive (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, 0 ≤ t → 0 < (z t).1 ∧ 0 < (z t).2

/-- **The orbit of a solution:** the closure of its positive orbit `{z t : t ≥ 0}`. The closure
contains the states just after interventions, which the left-continuous solutions of
`Params.IsControlledSolution` reach as right limits.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, the positive orbit
`Π⁺(Z₀, t₀)` before Definition 1, with initial time `t₀ = 0`. -/
def orbit (z : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure (z '' Ici 0)

namespace Params

variable (P : Params)

/-- **Threshold control: periodic solutions of order `k`.** `z` solves the controlled model
(`Params.IsControlledSolution`), has a least period `T` (`IsPeriod`), and has exactly `k`
intervention times, the times `t` with `I_b(t) = H_b`, in `(0, T]`. Counting over a least
period makes `k` the order of the solution rather than a multiple of it.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, Definition 1, an order-`k`
periodic trajectory, whose impulse points repeat after `k` impulses. -/
def IsOrderPeriodic (C : Control) (k : ℕ) (z : ℝ → ℝ × ℝ) : Prop :=
  P.IsControlledSolution C z ∧ ∃ T, IsPeriod z T ∧ (∀ T', IsPeriod z T' → T ≤ T') ∧
    {t ∈ Ioc 0 T | (z t).2 = C.H}.encard = k

/-- **Threshold control: orbital asymptotic stability.** The solution `z` is orbitally stable:
for every `ε > 0` there is `δ > 0` such that every solution `w` of the controlled model
(`Params.IsControlledSolution`) whose initial state lies within `δ` of the orbit of `z` (`orbit`)
stays within `ε` of it for all `t ≥ 0`; and there is `η > 0` such that the distance from `w t` to
the orbit of `z` tends to `0` as `t → ∞` for every such `w` whose initial state lies within `η`
of it.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 2, Definitions 3 and 4, for the
trajectory of `z` from the initial time `0`. -/
def IsOrbitallyAsymptoticallyStable (C : Control) (z : ℝ → ℝ × ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ w : ℝ → ℝ × ℝ, P.IsControlledSolution C w →
      infDist (w 0) (orbit z) < δ → ∀ t, 0 ≤ t → infDist (w t) (orbit z) < ε) ∧
    ∃ η > 0, ∀ w : ℝ → ℝ × ℝ, P.IsControlledSolution C w →
      infDist (w 0) (orbit z) < η → Tendsto (fun t => infDist (w t) (orbit z)) atTop (𝓝 0)

end Params

/-- **Periodic solutions under threshold-triggered mosquito control in a West Nile virus model.**
Let the parameters `μ_m, δ_m, K_m, c, β_bm, N_b, μ_b` be positive (`Params.Admissible`), and let
the threshold be `H_b > 0` and the fractions `p, q ∈ (0, 1)` (`Control.Admissible`). Write
`M* = K_m (μ_m - δ_m) / μ_m` (`Params.Mstar`),
`I_b* = c β_bm K_m N_b (μ_m - δ_m) / (c β_bm K_m (μ_m - δ_m) + μ_m μ_b N_b)` (`Params.Istar`),
`N_mq = μ_b N_b (1 - q) H_b / (c β_bm (N_b - (1 - q) H_b))` (`Params.Nmq`) and
`N_mh = μ_b N_b H_b / (c β_bm (N_b - H_b))` (`Params.Nmh`). For the model without control, with
vector field `f(M, I_b) = (μ_m M (1 - M / K_m) - δ_m M, c β_bm (1 - I_b / N_b) M - μ_b I_b)`
(`Params.field`):

1. if `μ_m < δ_m`, the disease-free equilibrium `(0, 0)` is globally asymptotically stable
   relative to the closed first quadrant `ℝ²₊` (`closedQuadrant`), and it is the only equilibrium
   in `ℝ²₊`; if `μ_m > δ_m`, `(0, 0)` is an equilibrium that is not stable relative to `ℝ²₊`, the
   endemic equilibrium `(M*, I_b*)` has `M*, I_b* > 0`, the equilibria in `ℝ²₊` are exactly
   `(0, 0)` and `(M*, I_b*)`, and `(M*, I_b*)` is globally asymptotically stable relative to
   `{(M, I_b) : M > 0, I_b ≥ 0}` (`mosquitoRegion`).

Stability and global asymptotic stability relative to a region are
`MathlibExt.Analysis.ODE.PlanarFlowStability.IsStable` and
`MathlibExt.Analysis.ODE.PlanarFlowStability.IsGloballyAsymptoticallyStable`. The region of the
endemic equilibrium leaves out the axis `M = 0`, on which `M' = 0`.

For the controlled model (solutions `Params.IsControlledSolution`, periodic solutions of order `k`
`Params.IsOrderPeriodic`, orbits `orbit` and orbital asymptotic stability
`Params.IsOrbitallyAsymptoticallyStable`), assume `μ_m > δ_m` and `H_b < I_b*`. Then:

2. every solution with `M(0) > 0` and `I_b(0) > 0` has `M(t) > 0` and `I_b(t) > 0` for all
   `t ≥ 0`, and there is a positive periodic solution of order 1;
3. if `(1 - p) M* < N_mq`, there is a positive periodic solution `z` of order 1 or 2, it is
   orbitally asymptotically stable, every positive periodic solution of order 1 or 2 has the same
   orbit as `z`, and no solution is periodic of order `k ≥ 3`;
4. if `(1 - p) N_mh > N_mq`, there is a positive periodic solution `z` of order 1, it is orbitally
   asymptotically stable, every positive periodic solution of order 1 has the same orbit as `z`,
   and no solution is periodic of order `k ≥ 2`.

Uniqueness of a periodic solution is uniqueness of its orbit, since every time shift of a
periodic solution is again one.

Source: L.-F. Nie and J.-Y. Shen, *A state-dependent vector control for a West Nile Virus model
from mosquitoes to birds*, arXiv:1604.08007v1 (2016), Section 3, Theorem 1, and Section 4,
Theorems 2, 3, 5 and 6, https://doi.org/10.48550/arXiv.1604.08007; published as
*A state-dependent control against transmission of West Nile virus from mosquitoes to birds*,
Nonlinear Dynamics 96(1) (2019) 751–763, https://doi.org/10.1007/s11071-019-04819-8. The source
states Theorem 2 without the assumptions `μ_m > δ_m` and `H_b < I_b*`, and uses `H_b < I_b*` so
that the solutions starting on the line `I_b = (1 - q) H_b` reach the threshold infinitely often. -/
theorem_wanted threshold_control_periodic_solutions (P : Params) (hP : P.Admissible)
    (C : Control) (hC : C.Admissible) :
    (P.μm < P.δm →
      IsGloballyAsymptoticallyStable P.field closedQuadrant 0 ∧
        ∀ e ∈ closedQuadrant, P.field e = 0 → e = 0) ∧
    (P.δm < P.μm →
      P.field 0 = 0 ∧ ¬ IsStable P.field closedQuadrant 0 ∧
        0 < P.Mstar ∧ 0 < P.Istar ∧ P.field (P.Mstar, P.Istar) = 0 ∧
        (∀ e ∈ closedQuadrant, P.field e = 0 → e = 0 ∨ e = (P.Mstar, P.Istar)) ∧
        IsGloballyAsymptoticallyStable P.field mosquitoRegion (P.Mstar, P.Istar)) ∧
    (P.δm < P.μm → C.H < P.Istar →
      (∀ z : ℝ → ℝ × ℝ, P.IsControlledSolution C z → 0 < (z 0).1 → 0 < (z 0).2 →
          IsPositive z) ∧
        (∃ z : ℝ → ℝ × ℝ, P.IsOrderPeriodic C 1 z ∧ IsPositive z) ∧
        ((1 - C.p) * P.Mstar < P.Nmq C →
          ∃ z : ℝ → ℝ × ℝ, (P.IsOrderPeriodic C 1 z ∨ P.IsOrderPeriodic C 2 z) ∧
            IsPositive z ∧ P.IsOrbitallyAsymptoticallyStable C z ∧
            (∀ w : ℝ → ℝ × ℝ, (P.IsOrderPeriodic C 1 w ∨ P.IsOrderPeriodic C 2 w) →
              IsPositive w → orbit w = orbit z) ∧
            ∀ k : ℕ, 3 ≤ k → ∀ w : ℝ → ℝ × ℝ, ¬ P.IsOrderPeriodic C k w) ∧
        (P.Nmq C < (1 - C.p) * P.Nmh C →
          ∃ z : ℝ → ℝ × ℝ, P.IsOrderPeriodic C 1 z ∧ IsPositive z ∧
            P.IsOrbitallyAsymptoticallyStable C z ∧
            (∀ w : ℝ → ℝ × ℝ, P.IsOrderPeriodic C 1 w → IsPositive w → orbit w = orbit z) ∧
            ∀ k : ℕ, 2 ≤ k → ∀ w : ℝ → ℝ × ℝ, ¬ P.IsOrderPeriodic C k w))

end WantedExt.Biology.Epidemiology.WestNileThresholdControlWanted
