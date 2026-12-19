/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Chandrasekhar's dynamical friction formula -/

open MeasureTheory

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Mean velocity change along the initial relative velocity accumulated per unit field-star
number density from all two-body hyperbolic encounters with impact parameter `b ≤ b_max`, at
relative speed `V`: `∫₀^{b_max} 2πb · 2mV / ((M + m)(1 + b²V⁴/(G²(M + m)²))) db`. -/
noncomputable def galEncounterDrag (G M m bmax V : ℝ) : ℝ :=
  ∫ b in (0 : ℝ)..bmax,
    2 * Real.pi * b * (2 * m * V / ((M + m) * (1 + b ^ 2 * V ^ 4 / (G ^ 2 * (M + m) ^ 2))))

/-- Mean acceleration of a test body of velocity `V` in an isotropic field with velocity
distribution `f(|w|)`, with the Coulomb logarithm `ln Λ` held constant:
`-4πG²m(M + m) ln Λ ∫ f(|w|) (V - w)/|V - w|³ d³w`. -/
noncomputable def galFrictionAcceleration (G M m logΛ : ℝ) (f : ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-(4 * Real.pi * G ^ 2 * m * (M + m) * logΛ)) •
    ∫ w : EuclideanSpace ℝ (Fin 3), (f ‖w‖ / ‖V - w‖ ^ 3) • (V - w)

/-- Error function `erf X = (2/√π) ∫₀^X e^{-t²} dt`. -/
noncomputable def galErf (X : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..X, Real.exp (-t ^ 2)

/-- Maxwellian speed distribution `f(s) = n (2πσ²)^{-3/2} e^{-s²/(2σ²)}`. -/
noncomputable def galMaxwellian (n σ s : ℝ) : ℝ :=
  n / (2 * Real.pi * σ ^ 2) ^ (3 / 2 : ℝ) * Real.exp (-s ^ 2 / (2 * σ ^ 2))

end

/-- **Chandrasekhar's dynamical friction formula.** For a test body of mass `M` and field stars of
mass `m`:
1. the encounter integral over impact parameters equals
   `2πG²m(M + m) ln(1 + Λ²) / V³` with `Λ = b_max V² / (G(M + m))` (so `≈ 4πG²m(M + m) ln Λ / V³`
   for `Λ ≫ 1`);
2. with the Coulomb logarithm held constant, for every isotropic distribution `f ≥ 0` (integrable
   against `s²`) the mean acceleration is
   `-16π²G²m(M + m) ln Λ (v_M/|v_M|³) ∫₀^{|v_M|} f(s) s² ds`: only slower field stars contribute;
3. for a Maxwellian of dispersion `σ` and mass density `ρ = nm` it equals
   `-(4πG²(M + m)ρ ln Λ / v_M³)(erf X - (2X/√π) e^{-X²}) v_M` with `X = v_M/(√2 σ)`, which is
   the page's formula with `M + m ≈ M` for `M ≫ m`.

Sources: S. Chandrasekhar, "Dynamical friction. I. General considerations: the coefficient of
dynamical friction", Astrophys. J. 97 (1943), 255–262, <https://doi.org/10.1086/144517>;
J. Binney and S. Tremaine, *Galactic Dynamics*, 2nd ed. (Princeton University Press, 2008),
Section 8.1. -/
public theorem_wanted chandrasekhar_dynamical_friction (G M m : ℝ) (hG : 0 < G) (hM : 0 < M)
    (hm : 0 < m) :
    (∀ bmax V : ℝ, 0 < bmax → 0 < V →
      galEncounterDrag G M m bmax V = 2 * Real.pi * G ^ 2 * m * (M + m) *
        Real.log (1 + (bmax * V ^ 2 / (G * (M + m))) ^ 2) / V ^ 3) ∧
    (∀ (logΛ : ℝ) (f : ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3)), V ≠ 0 → (∀ s, 0 ≤ f s) →
      Continuous f → MeasureTheory.IntegrableOn (fun s => f s * s ^ 2) (Set.Ioi 0) →
      galFrictionAcceleration G M m logΛ f V =
        (-(16 * Real.pi ^ 2 * G ^ 2 * m * (M + m) * logΛ) *
          (∫ s in (0 : ℝ)..‖V‖, f s * s ^ 2) / ‖V‖ ^ 3) • V) ∧
    ∀ (logΛ n σ : ℝ) (V : EuclideanSpace ℝ (Fin 3)), 0 < n → 0 < σ → V ≠ 0 →
      let X : ℝ := ‖V‖ / (Real.sqrt 2 * σ)
      galFrictionAcceleration G M m logΛ (galMaxwellian n σ) V =
        (-(4 * Real.pi * G ^ 2 * (M + m) * (n * m) * logΛ) / ‖V‖ ^ 3 *
          (galErf X - 2 * X / Real.sqrt Real.pi * Real.exp (-X ^ 2))) • V

end WantedExt.Physics.GalacticDynamics
