/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Balbus–Hawley magnetorotational instability -/

namespace WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- The local linearized ideal incompressible MHD system for axisymmetric perturbations
`∝ exp (i k z)` of a disk with angular velocity `Ω₀`, shear `q = dΩ/dln R`, epicyclic frequency
`κ² = 4Ω₀² + 2Ω₀q` and uniform vertical field with Alfvén speed `v_A`, acting on the amplitudes
`(δv_R, δv_φ, b_R, b_φ)` (field in velocity units): `∂ₜδv_R = 2Ω₀δv_φ + ikv_A b_R`,
`∂ₜδv_φ = -(κ²/(2Ω₀))δv_R + ikv_A b_φ`, `∂ₜb_R = ikv_A δv_R`, `∂ₜb_φ = ikv_A δv_φ + q b_R`. -/
noncomputable def fluidMRIMatrix (Ω₀ q k vA : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let κsq : ℝ := 4 * Ω₀ ^ 2 + 2 * Ω₀ * q
  let w : ℂ := Complex.I * ((k * vA : ℝ) : ℂ)
  !![0, ((2 * Ω₀ : ℝ) : ℂ), w, 0;
     ((-(κsq / (2 * Ω₀)) : ℝ) : ℂ), 0, 0, w;
     w, 0, 0, 0;
     0, w, (q : ℂ), 0]

/-- A normal mode of frequency `ω` of `fluidMRIMatrix Ω₀ q k vA`: a nonzero amplitude `a` such
that `y(t) = exp (-iωt) a` satisfies `dy/dt = L y` for all real `t`. -/
def fluidMRIMode (Ω₀ q k vA : ℝ) (ω : ℂ) : Prop :=
  ∃ a : Fin 4 → ℂ, a ≠ 0 ∧ ∀ t : ℝ,
    deriv (fun s : ℝ => fun i => Complex.exp (-(Complex.I * ω * (s : ℂ))) * a i) t =
      (fluidMRIMatrix Ω₀ q k vA).mulVec
        (fun i => Complex.exp (-(Complex.I * ω * (t : ℂ))) * a i)

end

/-- **Balbus–Hawley magnetorotational instability.** Let `Ω : ℝ → ℝ` be a positive rotation
law, differentiable at `R₀ > 0`, with `Ω₀ = Ω R₀`, `q = R₀ Ω'(R₀) = dΩ/dln R`,
`dΩ²/dln R = 2Ω₀q` and `κ² = 4Ω₀² + 2Ω₀q > 0`, and let `v_A > 0`. For the local linearized
system `fluidMRIMatrix` with vertical wavenumber `k ≠ 0`:

* a mode of frequency `ω` exists iff
  `ω⁴ - (κ² + 2k²v_A²)ω² + k²v_A²(k²v_A² + dΩ²/dln R) = 0`;
* a mode with `ω² < 0` exists iff `k²v_A² < -dΩ²/dln R`, so an unstable `k` exists iff
  `dΩ²/dR < 0` at `R₀`;
* for Keplerian rotation `Ω = A R^(-3/2)`, every unstable growth rate `√(-ω²)` is at most
  `½|dΩ/dln R| = (3/4)Ω₀`, and this rate is attained at `k²v_A² = (15/16)Ω₀²`, for every
  `v_A > 0`.

Sources: E. P. Velikhov, "Stability of an ideally conducting liquid flowing between cylinders
rotating in a magnetic field", Soviet Physics JETP 9 (1959), 995–998; S. Chandrasekhar,
"The stability of non-dissipative Couette flow in hydromagnetics", Proceedings of the National
Academy of Sciences 46 (1960), 253–257, doi:10.1073/pnas.46.2.253; S. A. Balbus and
J. F. Hawley, "A powerful local shear instability in weakly magnetized disks. I. Linear
analysis", The Astrophysical Journal 376 (1991), 214–222, doi:10.1086/170270. -/
public theorem_wanted balbus_hawley_mri (Ω : ℝ → ℝ) (R₀ vA : ℝ) (hR₀ : 0 < R₀)
    (hΩ : ∀ R : ℝ, 0 < R → 0 < Ω R) (hdiff : DifferentiableAt ℝ Ω R₀) (hvA : 0 < vA)
    (hκ : 0 < 4 * Ω R₀ ^ 2 + 2 * Ω R₀ * (R₀ * deriv Ω R₀)) :
    let Ω₀ : ℝ := Ω R₀
    let q : ℝ := R₀ * deriv Ω R₀
    let κsq : ℝ := 4 * Ω₀ ^ 2 + 2 * Ω₀ * q
    -- the dispersion relation
    (∀ k : ℝ, k ≠ 0 → ∀ ω : ℂ, fluidMRIMode Ω₀ q k vA ω ↔
      ω ^ 4 - ((κsq + 2 * k ^ 2 * vA ^ 2 : ℝ) : ℂ) * ω ^ 2 +
        ((k ^ 2 * vA ^ 2 * (k ^ 2 * vA ^ 2 + 2 * Ω₀ * q) : ℝ) : ℂ) = 0) ∧
    -- the instability criterion
    (∀ k : ℝ, k ≠ 0 →
      ((∃ ω : ℂ, ∃ s : ℝ, s < 0 ∧ ω ^ 2 = (s : ℂ) ∧ fluidMRIMode Ω₀ q k vA ω) ↔
        k ^ 2 * vA ^ 2 < -(2 * Ω₀ * q))) ∧
    ((∃ k : ℝ, k ≠ 0 ∧ ∃ ω : ℂ, ∃ s : ℝ, s < 0 ∧ ω ^ 2 = (s : ℂ) ∧
        fluidMRIMode Ω₀ q k vA ω) ↔ deriv (fun R => Ω R ^ 2) R₀ < 0) ∧
    -- the Keplerian maximal growth rate
    (∀ A : ℝ, 0 < A → (∀ R : ℝ, 0 < R → Ω R = A * R ^ (-(3 / 2) : ℝ)) →
      (1 / 2) * |q| = (3 / 4) * Ω₀ ∧
      (∀ k : ℝ, k ≠ 0 → ∀ ω : ℂ, ∀ s : ℝ, s < 0 → ω ^ 2 = (s : ℂ) →
        fluidMRIMode Ω₀ q k vA ω → Real.sqrt (-s) ≤ (3 / 4) * Ω₀) ∧
      ∃ k : ℝ, k ≠ 0 ∧ k ^ 2 * vA ^ 2 = (15 / 16) * Ω₀ ^ 2 ∧
        ∃ ω : ℂ, ω ^ 2 = ((-((3 / 4) * Ω₀) ^ 2 : ℝ) : ℂ) ∧ fluidMRIMode Ω₀ q k vA ω)

end WantedExt.Physics.AstrophysicalFluids
