/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess

/-! # Drift, mobility and conductivity in the relaxation-time model -/

namespace WantedExt.Physics

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- In the stationary relaxation-time model, carriers of mass `m > 0` collide at Poisson times
of rate `1 / τ`, with `τ > 0`. At an observation time chosen as the origin, `Npast t` counts
collisions in `[-t, 0)` and `Nfuture t` in `(0, t]`; these are independent Poisson processes.
The measurable age `age` is the time since the last collision: `age > t` exactly when there
was no collision in `[-t, 0)`. Post-collision velocities `U k`, indexed chronologically by
integers with `U 0` belonging to the last collision before the origin, are independent of
both collision histories, have mean zero, and have uniformly bounded expected norm.
Integrability states finite mean speed explicitly. No identical-distribution assumption
on the velocities is needed. Velocities and forces have `d` real components.

Between collisions the acceleration is `F / m`, so the observed velocity under any constant
force `F` is `U 0 + (age / m) • F`. The stationary age has exponential law of rate `1 / τ`,
is integrable, and has mean `τ`. Consequently the mean drift is `(τ / m) • F`, and the
mechanical mobility `μ = τ / m` satisfies `v_d = μ • F`, including zero force. Each nonzero
force component gives `μ = v_d / F`; with `d = 1` this is the scalar-force refinement.
For number density `n ≥ 0`, charge `q`, electric force `F = q • E`, and current density
`j = (n * q) • v_d`, Ohm's law is `j = σ • E`, where `σ = n * q ^ 2 * τ / m`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 43-3 and 43-4,
Eqs. (43.13)–(43.20), https://www.feynmanlectures.caltech.edu/I_43.html. The Poisson
collision model and uniform mean-speed bound are the relaxation-time model specified here;
positive mass, nonnegative number density and measurability are explicit physical and
probabilistic conditions. -/
public theorem_wanted relaxation_time_drift_mobility_conductivity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} {m τ n q : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hn : 0 ≤ n)
    (Npast Nfuture : ℝ≥0 → Ω → ℕ)
    (hPast : IsPoissonProcess Npast (Real.toNNReal (1 / τ)) P)
    (hFuture : IsPoissonProcess Nfuture (Real.toNNReal (1 / τ)) P)
    (hPastFuture : IndepFun (fun ω t ↦ Npast t ω) (fun ω t ↦ Nfuture t ω) P)
    (age : Ω → ℝ) (hAgeMeas : AEMeasurable age P)
    (hAge : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : ℝ) < age ω ↔ Npast t ω = 0)
    (U : ℤ → Ω → Fin d → ℝ)
    (hVelocityIntegrable : ∀ k : ℤ, Integrable (U k) P)
    (hVelocityMean : ∀ k : ℤ, ∫ ω, U k ω ∂P = 0)
    (hMeanSpeed : ∃ C : ℝ, ∀ k : ℤ, ∫ ω, ‖U k ω‖ ∂P ≤ C)
    (hVelocityTimes : IndepFun (fun ω k ↦ U k ω)
      (fun ω ↦ ((fun t ↦ Npast t ω), (fun t ↦ Nfuture t ω))) P) :
    let velocity : (Fin d → ℝ) → Ω → Fin d → ℝ :=
      fun F ω ↦ U 0 ω + (age ω / m) • F
    let vd : (Fin d → ℝ) → Fin d → ℝ := fun F ↦ ∫ ω, velocity F ω ∂P
    let μ : ℝ := τ / m
    let σ : ℝ := n * q ^ 2 * τ / m
    HasLaw age (expMeasure (1 / τ)) P ∧
    Integrable age P ∧
    (∫ ω, age ω ∂P) = τ ∧
    (∀ F : Fin d → ℝ,
      Integrable (velocity F) P ∧
      vd F = ((∫ ω, age ω ∂P) / m) • F ∧
      vd F = (τ / m) • F ∧
      vd F = μ • F ∧
      ∀ i : Fin d, vd F i = F i * τ / m ∧ (F i ≠ 0 → μ = vd F i / F i)) ∧
    vd 0 = 0 ∧
    ∀ E : Fin d → ℝ,
      let F : Fin d → ℝ := q • E
      let j : Fin d → ℝ := (n * q) • vd F
      j = σ • E

end WantedExt.Physics
