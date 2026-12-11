/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.EddingtonBarbier
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Order.Field

/-! # Residual intensity of a Milne–Eddington absorption line -/

open Filter MeasureTheory Set
open scoped Topology

namespace WantedExt.Physics

/-- In the pure-absorption Milne–Eddington model in local thermodynamic equilibrium, let
`B τc = a + b * τc` for continuum optical depth `τc ≥ 0`, with `a > 0` and `b ≥ 0`.
For each depth-independent line-to-continuum opacity ratio `β ≥ 0`, line optical depth is
`t = (1 + β) * τc`, so its source is `B (t / (1 + β))`.
Let `Iν β μ t` and `Ic μ t` be line and continuum intensities in their respective optical
depths, differentiable on `[0, ∞)` for every `0 < μ ≤ 1`, satisfying `μ * I' = I - S` and
`exp (-t / μ) * I t → 0` as `t → ∞`. Derivatives are within `[0, ∞)`, including the right
derivative at the surface. Then the emergent intensities are `a + b * μ / (1 + β)` and
`a + b * μ`, and their quotient is `(a + b * μ / (1 + β)) / (a + b * μ)`.

With angular flux `2 * π * ∫ μ in 0..1, I μ 0 * μ`, both angular integrands are interval
integrable. The line and continuum fluxes are `π * (a + (2 / 3) * b / (1 + β))` and
`π * (a + (2 / 3) * b)`. Their quotient `R β` is
`(a + (2 / 3) * b / (1 + β)) / (a + (2 / 3) * b)`, satisfies `0 < R β ≤ 1`, is
nonincreasing on `[0, ∞)`, and equals `1` if `β = 0` or `b = 0`. As `β → ∞`, it tends to
`a / (a + (2 / 3) * b) > 0`, so a strong absorption line retains a finite residual flux.

Sources: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020),
[Lecture 9](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture09.pdf),
the Milne–Eddington equation and its pure-absorption case, and
[Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf),
the Eddington–Barbier relation and the Eddington–Milne model. Lecture 9 gives a moment
approximation; Lecture 10 gives the flux evaluation at optical depth two thirds. These sources do
not prove the combined exact intensity and flux ratios, angular integrability, monotonicity and
limit stated here. -/
public theorem_wanted milneEddington_residualIntensity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (B : ℝ → ℝ) (hB : ∀ τc ∈ Ici (0 : ℝ), B τc = a + b * τc)
    (Iν : ℝ → ℝ → ℝ → ℝ) (Ic : ℝ → ℝ → ℝ)
    (hIν : ∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1,
      DifferentiableOn ℝ (Iν β μ) (Ici 0))
    (hIc : ∀ μ ∈ Ioc (0 : ℝ) 1, DifferentiableOn ℝ (Ic μ) (Ici 0))
    (hODEν : ∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      μ * derivWithin (Iν β μ) (Ici 0) t = Iν β μ t - B (t / (1 + β)))
    (hODEc : ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      μ * derivWithin (Ic μ) (Ici 0) t = Ic μ t - B t)
    (hInfinityν : ∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun t => Real.exp (-t / μ) * Iν β μ t) atTop (𝓝 0))
    (hInfinityc : ∀ μ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun t => Real.exp (-t / μ) * Ic μ t) atTop (𝓝 0)) :
    let r : ℝ → ℝ → ℝ := fun β μ => Iν β μ 0 / Ic μ 0
    let Fν : ℝ → ℝ := fun β => 2 * Real.pi * ∫ μ in (0 : ℝ)..1, Iν β μ 0 * μ
    let Fc : ℝ := 2 * Real.pi * ∫ μ in (0 : ℝ)..1, Ic μ 0 * μ
    let R : ℝ → ℝ := fun β => Fν β / Fc
    (∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1,
      Iν β μ 0 = a + b * μ / (1 + β) ∧ Ic μ 0 = a + b * μ ∧
        r β μ = (a + b * μ / (1 + β)) / (a + b * μ)) ∧
    IntervalIntegrable (fun μ => Ic μ 0 * μ) volume 0 1 ∧
    Fc = Real.pi * (a + (2 / 3) * b) ∧
    (∀ β ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun μ => Iν β μ 0 * μ) volume 0 1 ∧
      Fν β = Real.pi * (a + (2 / 3) * b / (1 + β)) ∧
      R β = (a + (2 / 3) * b / (1 + β)) / (a + (2 / 3) * b) ∧
      0 < R β ∧ R β ≤ 1 ∧ (β = 0 ∨ b = 0 → R β = 1)) ∧
    AntitoneOn R (Ici 0) ∧
    Tendsto R atTop (𝓝 (a / (a + (2 / 3) * b))) ∧
    0 < a / (a + (2 / 3) * b)

end WantedExt.Physics
