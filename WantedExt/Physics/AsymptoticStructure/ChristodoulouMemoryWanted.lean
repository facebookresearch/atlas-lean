/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # Christodoulou's nonlinear gravitational-wave memory -/

open Set Filter Topology Matrix MeasureTheory
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

open Real

@[expose] public section

/-- A function on the sphere lies in the span of the spherical harmonics of degree `ℓ ≤ 1`:
`f(θ, φ) = ∑_a c_a n^a(θ, φ)` with `n^a = (1, sin θ cos φ, sin θ sin φ, cos θ)`, for
`θ ∈ (0, π)`. -/
def asIsLowHarmonic (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ c : Fin 4 → ℝ, ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ, f θ φ = ∑ a, c a * asNullNormal θ φ a

end

/-- **Christodoulou's nonlinear memory.** Units `G = c = 1`. On `ℐ⁺ ≅ ℝ × S²`, in coordinates
`(u, θ, φ)`, let the shear `C_AB` (symmetric, trace-free) and the mass aspect `M` be smooth on
`ℝ × S²` and satisfy the mass-aspect evolution law of the Bondi–Sachs mass-loss theorem,
`∂_u M = -(1/8) N_AB N^AB + (1/4) D_A D_B N^AB`, `N_AB = ∂_u C_AB`. These are the properties
that Christodoulou and Klainerman establish for the limits at null infinity of vacuum spacetimes
arising from their asymptotically flat data. Assume, as they also show, that `C_AB` and `M` have
smooth limits `C_AB^±`, `M^±` as `u → ±∞` (with `D_A D_B C^AB` converging to the limits'
values), that `N_AB N^AB` is integrable in `u`, and that the end states have vanishing magnetic
part `ε^AB D_A D^C C^±_CB = 0` (`asSphereCurlDiv`; Bieri proves this for the
Christodoulou–Klainerman class). Let `ΔC_AB = C_AB^+ - C_AB^-`, `ΔM = M^+ - M^-` and
`ℱ = (1/8) ∫ N_AB N^AB du`. Then:

* there is a smooth `Φ` on `S²` with no `ℓ ≤ 1` components such that
  `ΔC_AB = (2 D_A D_B - q_AB D²) Φ` and `(1/4) D² (D² + 2) Φ = ΔM + ℱ`; `Φ` is the
  unique smooth solution of this equation without `ℓ ≤ 1` components;
* nonlinear memory: if `ΔM` has no components with `ℓ ≥ 2` but `ℱ` does, then `ΔC_AB ≠ 0`.

The displacement of test masses, proportional to `ΔC_AB / r`, is not encoded here.

Sources: D. Christodoulou, "Nonlinear nature of gravitation and gravitational-wave experiments",
Phys. Rev. Lett. 67 (1991), 1486–1489, doi:10.1103/PhysRevLett.67.1486; L. Bieri, "Answering
the parity question for gravitational wave memory", Phys. Rev. D 98 (2018), 124038,
doi:10.1103/PhysRevD.98.124038; H. Bondi, M. G. J. van der Burg, A. W. K. Metzner,
Proc. R. Soc. Lond. A 269 (1962), 21–52, doi:10.1098/rspa.1962.0161; R. K. Sachs,
Proc. R. Soc. Lond. A 270 (1962), 103–126, doi:10.1098/rspa.1962.0206. -/
public theorem_wanted christodoulou_nonlinearMemory
    (C : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ → ℝ → ℝ → ℝ)
    (Cp Cm : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Mp Mm : ℝ → ℝ → ℝ)
    (hC : asIsSmoothSphereTensor C) (hM : asIsSmoothSphereScalar M)
    (hCp : asIsSmoothSphereTensor (fun _ => Cp)) (hCm : asIsSmoothSphereTensor (fun _ => Cm))
    (hsymm : ∀ u θ φ : ℝ, (C u θ φ)ᵀ = C u θ φ)
    (htrace : ∀ u θ φ : ℝ, θ ∈ Ioo 0 π → ∑ A, ∑ B, (asRoundMetric θ)⁻¹ A B * C u θ φ A B = 0)
    (hevol : ∀ u θ φ : ℝ, θ ∈ Ioo 0 π →
      deriv (fun v => M v θ φ) u =
        -(1 / 8) * asSphereNormSq θ (asNews C u θ φ) +
          1 / 4 * asSphereDoubleDiv (fun y => asRaise (y 0) (asNews C u (y 0) (y 1))) ![θ, φ])
    (hlimC : ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ, ∀ A B : Fin 2,
      Tendsto (fun u => C u θ φ A B) atTop (𝓝 (Cp θ φ A B)) ∧
        Tendsto (fun u => C u θ φ A B) atBot (𝓝 (Cm θ φ A B)))
    (hlimM : ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      Tendsto (fun u => M u θ φ) atTop (𝓝 (Mp θ φ)) ∧
        Tendsto (fun u => M u θ φ) atBot (𝓝 (Mm θ φ)))
    (hlimDD : ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      Tendsto (fun u => asSphereDoubleDiv (fun y => asRaise (y 0) (C u (y 0) (y 1))) ![θ, φ])
          atTop (𝓝 (asSphereDoubleDiv (fun y => asRaise (y 0) (Cp (y 0) (y 1))) ![θ, φ])) ∧
        Tendsto (fun u => asSphereDoubleDiv (fun y => asRaise (y 0) (C u (y 0) (y 1))) ![θ, φ])
          atBot (𝓝 (asSphereDoubleDiv (fun y => asRaise (y 0) (Cm (y 0) (y 1))) ![θ, φ])))
    (hflux : ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      Integrable (fun u => asSphereNormSq θ (asNews C u θ φ)))
    (hmagnetic : ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      asSphereCurlDiv (fun y => Cp (y 0) (y 1)) ![θ, φ] = 0 ∧
        asSphereCurlDiv (fun y => Cm (y 0) (y 1)) ![θ, φ] = 0) :
    let ΔC : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ φ => Cp θ φ - Cm θ φ
    let ΔM : ℝ → ℝ → ℝ := fun θ φ => Mp θ φ - Mm θ φ
    let Flux : ℝ → ℝ → ℝ := fun θ φ => 1 / 8 * ∫ u, asSphereNormSq θ (asNews C u θ φ)
    let IsMemoryPotential : (ℝ → ℝ → ℝ) → Prop := fun Φ =>
      asIsSmoothSphereScalar (fun _ => Φ) ∧
      (∀ a : Fin 4, asSphereIntegral (fun θ φ => Φ θ φ * asNullNormal θ φ a) = 0) ∧
      ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
        1 / 4 * asSphereLaplacian
          (fun y => asSphereLaplacian (fun z => Φ (z 0) (z 1)) y + 2 * Φ (y 0) (y 1)) ![θ, φ] =
          ΔM θ φ + Flux θ φ
    (∃ Φ : ℝ → ℝ → ℝ, IsMemoryPotential Φ ∧
      (∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
        ΔC θ φ = (2 : ℝ) • asSphereHessian (fun y => Φ (y 0) (y 1)) ![θ, φ] -
          asSphereLaplacian (fun y => Φ (y 0) (y 1)) ![θ, φ] • asRoundMetric θ) ∧
      ∀ Ψ : ℝ → ℝ → ℝ, IsMemoryPotential Ψ → ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ, Ψ θ φ = Φ θ φ) ∧
    (asIsLowHarmonic ΔM → ¬ asIsLowHarmonic Flux → ∃ θ ∈ Ioo 0 π, ∃ φ : ℝ, ΔC θ φ ≠ 0)

end WantedExt.Physics.AsymptoticStructure
