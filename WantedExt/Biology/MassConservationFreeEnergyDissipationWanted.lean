/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace WantedExt.Biology.MassConservationFreeEnergyDissipationWanted

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
open scoped ContDiff

/-- Keller–Segel free energy of a density `w` on the plane with sensitivity `χ`:
`F[w] = ∫ w log w + (χ / (4π)) ∫∫ w(x) log ‖x - y‖ w(y) dy dx`, with the Euclidean
norm, Lebesgue measure, and the double integral taken as an iterated integral. -/
noncomputable def freeEnergy (χ : ℝ) (w : Plane → ℝ) : ℝ :=
  (∫ x, w x * Real.log (w x) ∂volume) +
    χ / (4 * Real.pi) *
      ∫ x, ∫ y, w x * Real.log ‖x - y‖ * w y ∂volume ∂volume

/-- Chemical potential `log u - χ v` at a fixed time. -/
noncomputable def chemicalPotential (χ : ℝ) (u v : Plane → ℝ → ℝ)
    (t : ℝ) (x : Plane) : ℝ :=
  Real.log (u x t) - χ * v x t

/-- Dissipation `∫ u |∇(log u - χ v)|²`, using the prerequisite's Euclidean gradient. -/
noncomputable def dissipation (χ : ℝ) (u v : Plane → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, u x t * ‖grad (chemicalPotential χ u v t) x‖ ^ 2 ∂volume

/-- **Mass conservation and free-energy dissipation in Keller–Segel.**
For a smooth, strictly positive solution of the whole-plane two-dimensional
parabolic–elliptic Patlak–Keller–Segel system with `χ > 0`, positive initial mass,
and rapidly decaying density, at every time `0 < t < T` mass has derivative zero
and equals its initial value, the equation has flux form
`∂ₜu = ∇ · (u ∇(log u - χ v))`, and the free energy
`∫ u log u + (χ / (4π)) ∫∫ u(x) log ‖x - y‖ u(y)` equals `∫ u log u - (χ / 2) ∫ u v`
and has derivative `-∫ u |∇(log u - χ v)|² ≤ 0`.
It is nonincreasing on `[0, T)` and bounded above by the initial free energy.

Rapid spatial decay is expressed by Schwartz density slices, including at zero;
the logarithmic Newtonian potential itself need not decay. The analytic
conditions for differentiation under the integral sign and whole-plane
integration by parts are explicit: integrable entropy and logarithmic interaction,
integrable dissipation, integrable flux and chemical-potential-weighted flux,
and locally uniform integrable bounds for the time derivatives of the density,
entropy, and interaction integrands. The initial-energy trace is required in
addition to the prerequisite's `L¹` initial trace. These conditions make precise
the smoothness, decay, and finiteness needed for the source's calculation.
All derivative conclusions use `HasDerivAt`.

Sources: J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional
Keller–Segel model in ℝ²", Comptes Rendus Mathématique 339(9) (2004), 611–616,
https://doi.org/10.1016/j.crma.2004.08.011; A. Blanchet, J. Dolbeault, and
B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and
qualitative properties of the solutions", Electronic Journal of Differential
Equations 2006(44) (2006), 1–33, Sec. 2,
https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf. -/
public theorem_wanted mass_conservation_and_free_energy_dissipation
    (χ : ℝ) (hχ : 0 < χ)
    (u₀ : Plane → ℝ) (hM : 0 < mass u₀)
    (T : ℝ) (hT : 0 < T)
    (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution χ u₀ T u v)
    (hsmooth_u : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => u z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hsmooth_v : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => v z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hpos : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 < u x t)
    (hdecay : ∀ t ∈ Set.Ico 0 T, ∃ w : SchwartzMap Plane ℝ,
      ∀ x, w x = u x t)
    (hfinite : ∀ t ∈ Set.Ico 0 T,
      Integrable (fun x => u x t * Real.log (u x t)) volume ∧
      Integrable (fun z : Plane × Plane =>
        u z.1 t * Real.log ‖z.1 - z.2‖ * u z.2 t) (volume.prod volume))
    (hdiss : ∀ t ∈ Set.Ioo 0 T,
      Integrable (fun x => u x t * ‖grad (chemicalPotential χ u v t) x‖ ^ 2) volume)
    (hflux : ∀ t ∈ Set.Ioo 0 T,
      Integrable (fun x => u x t • grad (chemicalPotential χ u v t) x) volume ∧
      Integrable (fun x => (chemicalPotential χ u v t x * u x t) •
        grad (chemicalPotential χ u v t) x) volume)
    (hdom : ∀ t ∈ Set.Ioo 0 T, ∃ ε : ℝ, 0 < ε ∧
      ∃ b : Plane → ℝ, ∃ c : Plane × Plane → ℝ,
        Integrable b volume ∧ Integrable c (volume.prod volume) ∧
        ∀ s ∈ Set.Ioo 0 T, |s - t| < ε →
          (∀ x, |timeDeriv u x s| +
            |(Real.log (u x s) + 1) * timeDeriv u x s| ≤ b x) ∧
          (∀ x y, |timeDeriv u x s * Real.log ‖x - y‖ * u y s| +
            |u x s * Real.log ‖x - y‖ * timeDeriv u y s| ≤ c (x, y)))
    (henergy_trace : Filter.Tendsto (fun t => freeEnergy χ (fun x => u x t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (freeEnergy χ u₀))) :
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => mass (fun x => u x s)) 0 t ∧
      mass (fun x => u x t) = mass u₀ ∧
      (∀ x, timeDeriv u x t =
        divergence (fun y => u y t • grad (chemicalPotential χ u v t) y) x) ∧
      freeEnergy χ (fun x => u x t) =
        (∫ x, u x t * Real.log (u x t) ∂volume) -
          χ / 2 * ∫ x, u x t * v x t ∂volume ∧
      HasDerivAt (fun s => freeEnergy χ (fun x => u x s))
        (-dissipation χ u v t) t ∧
      -dissipation χ u v t ≤ 0) ∧
    AntitoneOn (fun t => freeEnergy χ (fun x => u x t)) (Set.Ico 0 T) ∧
    (∀ t ∈ Set.Ico 0 T, freeEnergy χ (fun x => u x t) ≤ freeEnergy χ u₀)

end WantedExt.Biology.MassConservationFreeEnergyDissipationWanted
