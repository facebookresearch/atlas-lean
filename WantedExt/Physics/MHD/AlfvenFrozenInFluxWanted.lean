/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Alfvén's frozen-in magnetic flux theorem -/

open MeasureTheory

namespace WantedExt.Physics.MHD

open WantedExt.Physics.AstrophysicalFluids

/-- **Alfvén's frozen-in flux theorem.** Let `u` be a `C²` velocity field on `ℝ³` with `C²` flow
map `φ` (`∂ₜφₜ(a) = u(t, φₜ(a))`, `φ₀ = id`), let `B` be a `C²` magnetic field obeying the ideal
induction equation `∂ₜB = ∇ × (u × B)`, `∇ · B = 0` (`mhdInductionOn` with `η = 0`), and let
`ρ > 0` be `C¹` with `∂ₜρ + ∇ · (ρu) = 0`. Then:

* for every `C¹` parametrized surface `X : [0,1]² → ℝ³` with moving image `Sₜ = φₜ(S₀)`, the flux
  `∫_{[0,1]²} B(t, Xₜ(s)) · (∂₁Xₜ × ∂₂Xₜ)(s) ds`, with `Xₜ = φₜ ∘ X`, is independent of `t`;
* Cauchy's formula `(B/ρ)(t, φₜ(a)) = Dφₜ(a) (B/ρ)(0, a)` holds;
* hence every curve tangent to `B(0, ·)` is carried by `φₜ` to a curve tangent to `B(t, ·)`.

Sources: H. Alfvén, "Existence of electromagnetic-hydrodynamic waves", Nature 150 (1942),
405–406, doi:10.1038/150405d0; H. K. Moffatt, *Magnetic Field Generation in Electrically
Conducting Fluids*, Cambridge University Press (1978), ISBN 0-521-21640-0. -/
public theorem_wanted alfven_frozen_in_flux
    (u B : ℝ → fluidE3 → fluidE3) (ρ : ℝ → fluidE3 → ℝ) (φ : ℝ → fluidE3 → fluidE3)
    (hu : ContDiff ℝ 2 (fun z : ℝ × fluidE3 => u z.1 z.2))
    (hB : ContDiff ℝ 2 (fun z : ℝ × fluidE3 => B z.1 z.2))
    (hρ : ContDiff ℝ 1 (fun z : ℝ × fluidE3 => ρ z.1 z.2)) (hρpos : ∀ t x, 0 < ρ t x)
    (hφ : ContDiff ℝ 2 (fun z : ℝ × fluidE3 => φ z.1 z.2))
    (hflow : ∀ t a, HasDerivAt (fun s => φ s a) (u t (φ t a)) t) (hφ₀ : ∀ a, φ 0 a = a)
    (hind : mhdInductionOn 0 u B Set.univ Set.univ)
    (hmass : ∀ t x, deriv (fun s => ρ s x) t + fluidDiv (fun y => ρ t y • u t y) x = 0) :
    -- conservation of flux through material surfaces
    (∀ X : ℝ × ℝ → fluidE3, ContDiff ℝ 1 X →
      let flux : ℝ → ℝ := fun t =>
        ∫ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          fluidDot (B t (φ t (X s)))
            (fluidCross (fderiv ℝ (fun w => φ t (X w)) s (1, 0))
              (fderiv ℝ (fun w => φ t (X w)) s (0, 1)))
      ∀ t : ℝ, flux t = flux 0) ∧
    -- Cauchy's solution formula
    (∀ t a, (ρ t (φ t a))⁻¹ • B t (φ t a) = fderiv ℝ (φ t) a ((ρ 0 a)⁻¹ • B 0 a)) ∧
    -- field lines are material lines
    (∀ γ : ℝ → fluidE3, ∀ lam : ℝ → ℝ, (∀ s, HasDerivAt γ (lam s • B 0 (γ s)) s) →
      ∀ t s, ∃ c : ℝ, HasDerivAt (fun s' => φ t (γ s')) (c • B t (φ t (γ s))) s)

end WantedExt.Physics.MHD
