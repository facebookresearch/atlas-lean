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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

open Set
open scoped ContDiff

namespace WantedExt.Physics

/-- Space-time `ℝᵈ × ℝ`, with space points in `EuclideanSpace ℝ (Fin d)`. -/
public abbrev ShockSpacetime (d : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ

/-- State space `ℝᵐ`, as `EuclideanSpace ℝ (Fin m)`. -/
public abbrev ShockState (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The shock surface `Σ`, the zero set of the level-set function `ψ` in `Ω`. -/
public def shockSurface (d : ℕ) (Ω : Set (ShockSpacetime d)) (ψ : ShockSpacetime d → ℝ) :
    Set (ShockSpacetime d) :=
  {p ∈ Ω | ψ p = 0}

/-- The region `Ω₋` on the negative side of the shock surface. -/
public def shockSideMinus (d : ℕ) (Ω : Set (ShockSpacetime d)) (ψ : ShockSpacetime d → ℝ) :
    Set (ShockSpacetime d) :=
  {p ∈ Ω | ψ p < 0}

/-- The region `Ω₊` on the positive side of the shock surface. -/
public def shockSidePlus (d : ℕ) (Ω : Set (ShockSpacetime d)) (ψ : ShockSpacetime d → ℝ) :
    Set (ShockSpacetime d) :=
  {p ∈ Ω | ψ p > 0}

/-- Spatial gradient of `ψ` at `p`, the spatial part `νₓ` of the space-time normal
(up to the common positive normalizing factor). -/
public noncomputable def shockSpatialGrad (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y => ψ (y, p.2)) p.1

/-- Time partial of `ψ` at `p`, the time part `νₜ` of the space-time normal
(up to the common positive normalizing factor). -/
public noncomputable def shockTimeDeriv (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : ℝ :=
  deriv (fun τ => ψ (p.1, τ)) p.2

/-- Spatial unit normal `𝐧 = νₓ / |νₓ|` of the shock surface at `p`. -/
public noncomputable def shockNormal (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : EuclideanSpace ℝ (Fin d) :=
  ‖shockSpatialGrad d ψ p‖⁻¹ • shockSpatialGrad d ψ p

/-- Normal shock speed `s = -νₜ / |νₓ|` at `p`. -/
public noncomputable def shockSpeed (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : ℝ :=
  -(shockTimeDeriv d ψ p) / ‖shockSpatialGrad d ψ p‖

/-- Time partial `∂φ/∂t` of a test function at `p`. -/
public noncomputable def testTimeDeriv (d m : ℕ) (φ : ShockSpacetime d → ShockState m)
    (p : ShockSpacetime d) : ShockState m :=
  (fderiv ℝ (fun τ : ℝ => φ (p.1, τ)) p.2) 1

/-- Spatial partial `∂φ/∂xⱼ` of a test function at `p`, along the `j`-th basis vector. -/
public noncomputable def testSpaceDeriv (d m : ℕ) (φ : ShockSpacetime d → ShockState m)
    (j : Fin d) (p : ShockSpacetime d) : ShockState m :=
  (fderiv ℝ (fun h : ℝ => φ (p.1 + h • EuclideanSpace.single j (1 : ℝ), p.2)) 0) 1

/-- Weak-form integrand `𝐔·∂φ/∂t + ∑ⱼ 𝐅ⱼ(𝐔)·∂φ/∂xⱼ` at `p`. -/
public noncomputable def weakIntegrand (d m : ℕ)
    (F : ShockState m → Matrix (Fin m) (Fin d) ℝ)
    (U φ : ShockSpacetime d → ShockState m) (p : ShockSpacetime d) : ℝ :=
  (∑ i : Fin m, (U p) i * (testTimeDeriv d m φ p) i) +
    ∑ j : Fin d, ∑ i : Fin m, (F (U p)) i j * (testSpaceDeriv d m φ j p) i

/-- `i`-th component of `∂𝐔/∂t + ∑ⱼ ∂(𝐅ⱼ(𝐔))/∂xⱼ` at `p`. -/
public noncomputable def conservationResidual (d m : ℕ)
    (F : ShockState m → Matrix (Fin m) (Fin d) ℝ)
    (U : ShockSpacetime d → ShockState m) (p : ShockSpacetime d) (i : Fin m) : ℝ :=
  deriv (fun τ => (U (p.1, τ)) i) p.2 +
    ∑ j : Fin d, deriv (fun h => (F (U (p.1 + h • EuclideanSpace.single j (1 : ℝ), p.2))) i j)
      (0 : ℝ)

/-- Momentum index: `j : Fin d` sits at position `j.val + 1` in `Fin (d + 2)`. -/
public def eulerMomentumIdx (d : ℕ) (j : Fin d) : Fin (d + 2) :=
  ⟨j.val + 1, by have hj := j.isLt; omega⟩

/-- Density `ρ = U 0` of an Euler state `𝐔 = (ρ, ρ𝐮, ρE)`. -/
public noncomputable def eulerDensity (d : ℕ) (U : ShockState (d + 2)) : ℝ :=
  U ⟨0, by omega⟩

/-- Momentum component `ρuⱼ` of an Euler state. -/
public noncomputable def eulerMomentum (d : ℕ) (U : ShockState (d + 2)) (j : Fin d) : ℝ :=
  U (eulerMomentumIdx d j)

/-- Total energy density `ρE` of an Euler state. -/
public noncomputable def eulerEnergy (d : ℕ) (U : ShockState (d + 2)) : ℝ :=
  U (Fin.last (d + 1))

/-- Ideal-gas pressure `p = (γ - 1)(ρE - |m|²/(2ρ))` of an Euler state. -/
public noncomputable def eulerPressure (d : ℕ) (γ : ℝ) (U : ShockState (d + 2)) : ℝ :=
  (γ - 1) * (eulerEnergy d U - (∑ j : Fin d, (eulerMomentum d U j) ^ 2) / (2 * eulerDensity d U))

/-- Admissible Euler states: positive density. This is the open state domain
`𝒪 = {ρ > 0}` for the Euler instantiation. -/
public def eulerStateDomain (d : ℕ) : Set (ShockState (d + 2)) :=
  {U | 0 < eulerDensity d U}

/-- Total enthalpy per unit mass `H = (ρE + p) / ρ` of an Euler state. -/
public noncomputable def eulerEnthalpy (d : ℕ) (γ : ℝ) (U : ShockState (d + 2)) : ℝ :=
  (eulerEnergy d U + eulerPressure d γ U) / eulerDensity d U

/-- Compressible Euler flux as a `(d+2) × d` matrix: mass row `ρuⱼ`, momentum rows
`(ρuₖ)(ρuⱼ)/ρ + p δₖⱼ`, energy row `H ρuⱼ`. Entrywise `C¹` on `eulerStateDomain`. -/
public noncomputable def eulerFlux (d : ℕ) (γ : ℝ) (U : ShockState (d + 2)) :
    Matrix (Fin (d + 2)) (Fin d) ℝ :=
  Matrix.of (fun i j =>
    if _h0 : i.val = 0 then eulerMomentum d U j
    else if _hlast : i.val = d + 1 then eulerEnthalpy d γ U * eulerMomentum d U j
    else
      let k : Fin d := ⟨i.val - 1, by have hi := i.isLt; omega⟩
      (eulerMomentum d U k * eulerMomentum d U j) / eulerDensity d U +
        eulerPressure d γ U * (if k = j then 1 else 0))

/-- **Rankine–Hugoniot jump condition for hyperbolic systems of conservation laws.**
Let `Ω ⊆ ℝᵈ × (0, T)` (`d ≥ 1`) be open, let `𝐅 : 𝒪 → ℝᵐˣᵈ` be a `C¹` flux on an open state
domain `𝒪 ⊆ ℝᵐ`, and let the shock surface `Σ ⊂ Ω` be the zero set of a smooth (`C^∞`)
level-set function `ψ`, dividing `Ω` into the open regions `Ω₋ = {ψ < 0}` and `Ω₊ = {ψ > 0}`,
with the space-time normal oriented from `Ω₋` into `Ω₊` (the direction of `∇ψ`), spatial
normal `𝐧 = νₓ / |νₓ|` and normal shock speed `s = -νₜ / |νₓ|` with `νₓ ≠ 𝟎` on `Σ`. Suppose
`𝐔 : Ω → 𝒪` is `C¹` on each side `Ω±` and extends continuously with one-sided limits `𝐔±`
to `Σ`.

Then `𝐔` is a distributional (weak) solution of `∂𝐔/∂t + ∑ⱼ ∂(𝐅ⱼ(𝐔))/∂xⱼ = 𝟎`, i.e. the
weak integral vanishes for every test function `𝛗 ∈ C_c^∞(Ω; ℝᵐ)` (smooth, compactly
supported, with closed support `tsupport 𝛗 ⊆ Ω`), if and only if `𝐔` satisfies the PDE
classically on `Ω₋ ∪ Ω₊` and the Rankine–Hugoniot jump condition
`s(𝐔₊ - 𝐔₋) = (𝐅(𝐔₊) - 𝐅(𝐔₋))·𝐧` holds at every point of `Σ`.

Applied to the compressible Euler system `𝐔 = (ρ, ρ𝐮, ρE)` (`m = d + 2`,
`𝒪 = eulerStateDomain = {ρ > 0}`, `𝐅 = eulerFlux` the ideal-gas Euler flux, stationary
shock `s = 0`), the jump condition is conservation of normal mass flux `[ρuₙ] = 0`, normal
and tangential momentum flux (`[ρuₙ² + p] = 0` normal, `[ρuₙ 𝐮ₜ] = 𝟎` tangential), and total
enthalpy flux `[ρH uₙ] = 0` with `H = eulerEnthalpy = (ρE + p)/ρ`.

The one-sided traces are required to take values in `𝒪` on `Σ`, implicit in the page's
conclusion where `𝐅(𝐔±)` is evaluated. The flux is `C¹` entrywise, which for finite `m × d`
is the page's `C¹` flux. The level-set description of `Σ` with nonvanishing spatial gradient
encodes the page's smooth oriented hypersurface with `νₓ ≠ 𝟎`.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS Graduate Studies in
Mathematics 19, 2010), Section 3.4.1, Theorem 1, <https://bookstore.ams.org/gsm-19-r>;
C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed. (Springer,
2016), Section 3.1, <https://doi.org/10.1007/978-3-662-49451-6>. -/
public theorem_wanted rankine_hugoniot_jump_condition
    (d m : ℕ) (hd : 1 ≤ d)
    (T : ℝ)
    (Ω : Set (ShockSpacetime d)) (hΩ : IsOpen Ω)
    (hΩT : Ω ⊆ univ ×ˢ Ioo 0 T)
    (O : Set (ShockState m)) (hO : IsOpen O)
    (F : ShockState m → Matrix (Fin m) (Fin d) ℝ)
    (hF : ∀ i : Fin m, ∀ j : Fin d, ContDiffOn ℝ 1 (fun u => (F u) i j) O)
    (ψ : ShockSpacetime d → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hspatial : ∀ p ∈ shockSurface d Ω ψ, shockSpatialGrad d ψ p ≠ 0)
    (U : ShockSpacetime d → ShockState m)
    (hUrange : ∀ p ∈ Ω, U p ∈ O)
    (hUleft : ContDiffOn ℝ 1 U (shockSideMinus d Ω ψ))
    (hUright : ContDiffOn ℝ 1 U (shockSidePlus d Ω ψ))
    (Uminus Uplus : ShockSpacetime d → ShockState m)
    (hUminusCont : ContinuousOn Uminus (shockSideMinus d Ω ψ ∪ shockSurface d Ω ψ))
    (hUplusCont : ContinuousOn Uplus (shockSidePlus d Ω ψ ∪ shockSurface d Ω ψ))
    (hUminusEq : ∀ p ∈ shockSideMinus d Ω ψ, Uminus p = U p)
    (hUplusEq : ∀ p ∈ shockSidePlus d Ω ψ, Uplus p = U p)
    (hUminusRange : ∀ p ∈ shockSurface d Ω ψ, Uminus p ∈ O)
    (hUplusRange : ∀ p ∈ shockSurface d Ω ψ, Uplus p ∈ O) :
    (∀ (φ : ShockSpacetime d → ShockState m),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ p in Ω, weakIntegrand d m F U φ p = 0)
    ↔
    ((∀ p ∈ shockSideMinus d Ω ψ ∪ shockSidePlus d Ω ψ, ∀ i : Fin m,
        conservationResidual d m F U p i = 0)
      ∧
      (∀ p ∈ shockSurface d Ω ψ, ∀ i : Fin m,
        shockSpeed d ψ p * ((Uplus p) i - (Uminus p) i)
          = ∑ j : Fin d, ((F (Uplus p)) i j - (F (Uminus p)) i j) *
            (shockNormal d ψ p) j))

end WantedExt.Physics
