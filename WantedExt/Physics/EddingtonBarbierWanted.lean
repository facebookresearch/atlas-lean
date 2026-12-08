/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.RemoteSensing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The Eddington–Barbier relation -/

open Filter MeasureTheory Set
open scoped Topology

namespace WantedExt.Physics

/-- In a semi-infinite plane-parallel atmosphere, let optical depth `t ≥ 0` increase inward.
For `0 < μ ≤ 1`, a continuous source `S` of at most linear growth and a differentiable intensity
`I` satisfying `μ * I' = I - S` and `exp (-t / μ) * I t → 0` have emergent intensity
`I 0 = ∫ t in Ici 0, S t * exp (-t / μ) / μ`; this integral converges. Derivatives are taken within
`Ici 0`, so the surface derivative is a right derivative. This is the semi-infinite counterpart
of `EarthScience.RadiativeTransfer.explicit_form`.

Write `I₀ ν` for the source integral in direction `ν`. If `S t = a + b * t` for `t ≥ 0`, then
`I 0 = a + b * μ = S μ`, and `I₀ ν = a + b * ν = S ν` for every `0 < ν ≤ 1`. The emergent flux
`F = 2 * π * ∫ ν in 0..1, I₀ ν * ν` equals both `π * (a + 2 * b / 3)` and `π * S (2 / 3)`.
When `a + b ≠ 0`, the limb-darkening quotient is `I₀ ν / I₀ 1 = (a + b * ν) / (a + b)`.
The evaluations at optical depths `μ` and `2 / 3` assume that the source is affine.

Sources: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020),
[Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf),
slide “Emergent intensity from atmosphere” (slide 12, intensity relation in the gray Eddington
atmosphere), and
[Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf),
the flux relation and Eddington–Milne model. The quotient follows by dividing the intensity
relation by its value at `ν = 1`; neither lecture states it in this form. -/
public theorem_wanted eddington_barbier (S I : ℝ → ℝ) (μ : ℝ) (hμ : μ ∈ Ioc (0 : ℝ) 1)
    (hS : ContinuousOn S (Ici 0))
    (hGrowth : ∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), |S t| ≤ C * (1 + t))
    (hI : DifferentiableOn ℝ I (Ici 0))
    (hODE : ∀ t ∈ Ici (0 : ℝ), μ * derivWithin I (Ici 0) t = I t - S t)
    (hInfinity : Tendsto (fun t => Real.exp (-t / μ) * I t) atTop (𝓝 0)) :
    let I₀ : ℝ → ℝ := fun ν => ∫ t in Ici (0 : ℝ), S t * Real.exp (-t / ν) / ν
    IntegrableOn (fun t => S t * Real.exp (-t / μ) / μ) (Ici 0) ∧ I 0 = I₀ μ ∧
      ∀ (a b : ℝ) (_hLinear : ∀ t ∈ Ici (0 : ℝ), S t = a + b * t),
        (I 0 = a + b * μ ∧ I 0 = S μ) ∧
        (∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν = a + b * ν ∧ I₀ ν = S ν) ∧
        IntervalIntegrable (fun ν => I₀ ν * ν) volume 0 1 ∧
        (let F : ℝ := 2 * Real.pi * ∫ ν in (0 : ℝ)..1, I₀ ν * ν
         F = Real.pi * (a + 2 * b / 3) ∧ F = Real.pi * S (2 / 3)) ∧
        (a + b ≠ 0 → ∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν / I₀ 1 = (a + b * ν) / (a + b))

end WantedExt.Physics
