/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.ODE.OptimalVelocityWanted

noncomputable def ovField (N : ℕ) (α : ℝ) (V : ℝ → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i => z.2 (finRotate N i) - z.2 i,
   fun i => α * (V (z.1 i) - z.2 i))

def linearizedField {𝕜 : Type*} [CommRing 𝕜] (N : ℕ) (α β : 𝕜)
    (z : (Fin N → 𝕜) × (Fin N → 𝕜)) : (Fin N → 𝕜) × (Fin N → 𝕜) :=
  (fun i => z.2 (finRotate N i) - z.2 i,
   fun i => α * (β * z.1 i - z.2 i))

noncomputable def fourierMode (N k : ℕ) (j : Fin N) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

def modeRoot (N : ℕ) (α β : ℝ) (k : ℕ) (μ : ℂ) : Prop :=
  μ ^ 2 + (α : ℂ) * μ - (α : ℂ) * (β : ℂ) *
    (Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1) = 0

def modeUnstable (N : ℕ) (α β : ℝ) (k : ℕ) : Prop :=
  ∃ μ : ℂ, modeRoot N α β k μ ∧ 0 < μ.re

def ringUnstable (N : ℕ) (α β : ℝ) : Prop :=
  ∃ μ : ℂ, ∃ z : (Fin N → ℂ) × (Fin N → ℂ),
    z ≠ 0 ∧ (∑ i, z.1 i) = 0 ∧
      linearizedField N (α : ℂ) (β : ℂ) z = μ • z ∧ 0 < μ.re

/-- **Ring-road Optimal Velocity model and linear string-instability onset.** For `N ≥ 3`,
`L > 0`, `α > 0`, `vmax ≥ 0`, and a nondecreasing `C¹` optimal-velocity function on positive
headways
with values in `[0, vmax]`, the uniform flow has spacing `hstar = L / N` and speed
`vstar = V hstar`. In headway and velocity coordinates the OV equations are `ovField`,
with cyclic successor `finRotate N`; the positive headways sum to `L`. The uniform flow
is a relative equilibrium in positions and an equilibrium in these coordinates.

Its derivative is `linearizedField N α β`, where `β = deriv V hstar ≥ 0`. Nonzero Fourier
modes have zero total headway deviation, and their eigenvalues are exactly the roots of
`μ² + α μ - α β (exp(2π i k / N) - 1) = 0`. Mode `k` has a root with positive real part
exactly when `2 β cos²(π k / N) > α`. The quotient formulation requires a nonzero cosine;
the midpoint mode of an even ring never has positive growth. The ring's linearization
on the fixed-length tangent space is unstable exactly when some nonzero mode is unstable,
equivalently when `β > α / (2 cos²(π / N))`.

The threshold tends to `α / 2` as the vehicle count grows. For fixed slope `β > α / 2`,
the first mode is unstable on all sufficiently large rings; this comparison keeps the
headway fixed (and scales the road length), rather than varying `V'(L / N)` at fixed `L`.
Instability here means a positive-real-part eigenvalue, without a claim of nonlinear wave
existence or asymptotic stability at threshold equality.

Sources: M. Bando et al., *Physical Review E* 51 (1995), 1035–1042, Sections II–III,
equation (3.7), https://doi.org/10.1103/PhysRevE.51.1035; Y. Sugiyama et al.,
*New Journal of Physics* 10 (2008), 033001, Section 2,
https://doi.org/10.1088/1367-2630/10/3/033001. -/
theorem_wanted ring_road_optimal_velocity_instability (N : ℕ) (hN : 3 ≤ N)
    (L α vmax : ℝ) (hL : 0 < L) (hα : 0 < α) (hvmax : 0 ≤ vmax)
    (V : ℝ → ℝ) (hV : ContDiffOn ℝ 1 V (Ioi 0))
    (hmono : MonotoneOn V (Ioi 0)) (hrange : ∀ h ∈ Ioi 0, V h ∈ Icc 0 vmax) :
    let hstar : ℝ := L / (N : ℝ)
    let vstar : ℝ := V hstar
    let β : ℝ := deriv V hstar
    let zstar : (Fin N → ℝ) × (Fin N → ℝ) :=
      (fun _ => hstar, fun _ => vstar)
    0 < hstar ∧ vstar ∈ Icc 0 vmax ∧ (∑ i, zstar.1 i) = L ∧
    ovField N α V zstar = 0 ∧
    (∀ z : (Fin N → ℝ) × (Fin N → ℝ), (∑ i, (ovField N α V z).1 i) = 0) ∧
    0 ≤ β ∧ DifferentiableAt ℝ (ovField N α V) zstar ∧
    (∀ y : (Fin N → ℝ) × (Fin N → ℝ),
      fderiv ℝ (ovField N α V) zstar y = linearizedField N α β y) ∧
    (∀ k : ℕ, 1 ≤ k → k < N →
      (∑ j, fourierMode N k j) = 0 ∧
      (∀ μ : ℂ, modeRoot N α β k μ ↔
        ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
          linearizedField N (α : ℂ) (β : ℂ)
            (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j) =
          μ • (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j)) ∧
      (modeUnstable N α β k ↔ α < 2 * β * (Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2) ∧
      (Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ≠ 0 →
        (modeUnstable N α β k ↔
          α / (2 * (Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2) < β))) ∧
    (Even N → ¬ modeUnstable N α β (N / 2)) ∧
    (ringUnstable N α β ↔ ∃ k : ℕ, 1 ≤ k ∧ k < N ∧ modeUnstable N α β k) ∧
    (ringUnstable N α β ↔ α / (2 * (Real.cos (Real.pi / (N : ℝ))) ^ 2) < β) ∧
    Tendsto (fun M : ℕ => α / (2 * (Real.cos (Real.pi / (M : ℝ))) ^ 2))
      atTop (𝓝 (α / 2)) ∧
    (α / 2 < β → ∀ᶠ M : ℕ in atTop,
      3 ≤ M ∧ modeUnstable M α β 1 ∧ ringUnstable M α β)

end MathlibExt.Analysis.ODE.OptimalVelocityWanted
