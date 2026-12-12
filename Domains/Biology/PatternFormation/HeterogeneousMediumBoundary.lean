/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed boundary conditions for an activator–inhibitor system in a heterogeneous medium

A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney study a two-species
reaction–diffusion system on a planar domain `Ω̃` in which the reaction kinetics change across
an interior curve `Γ = ∂Ω`: inside `Ω` the activator `u` and the inhibitor `v` follow the
kinetics `f` and `g`, while in the surrounding region the activator relaxes to a level `R` at
rate `ρ` and the inhibitor follows slow kinetics. When the surrounding region is a slender
layer and `ρ` is large, their formal asymptotic reduction replaces the heterogeneity by mixed
boundary conditions on `Γ`: the Dirichlet condition `u = R` and the no-flux condition
`∇v · n = 0`.

This module states the heterogeneous and reduced steady-state problems and proves the
boundary-layer computations the source's reduction rests on: in the layer the activator solves
`u'' + η² ρ (R - u) = 0`, whose solutions are `R + A cosh(√ρ η (F - ζ))` and which stay within
`|A| cosh(√ρ η (F - ζ))` of `R`, and the inhibitor solves `v'' = 0` with no flux at the outer
wall, so its transverse derivative vanishes across the layer and in particular at `Γ`.

## Main definitions

* `IsHeterogeneousSteadyState f g g₂ D R ρ Ω Ω̃ u v`: a steady state of the heterogeneous
  problem on `Ω̃`, with the exterior relaxation of the activator and homogeneous Neumann
  conditions on `∂Ω̃`.
* `IsReducedSteadyState f g D R Ω u v`: a steady state of the reduced problem — `Δu + f(u,v) = 0`
  and `D Δv + g(u,v) = 0` weakly in `Ω` (`CylinderSobolev.IsWeakLaplacianOn`), `u = R` on `∂Ω`
  in the weak sense `u - R ∈ H¹₀(Ω)` (`PoissonDirichlet.MemH10On`), which also makes `u` an
  `H¹(Ω)` function, and `v` in the Neumann class of `Ω` (`NeumannCylinder.MemNeumannH2`), which
  is the weak form of `∇v · n = 0`.
* `exteriorActivator R A c F`: the layer profile `ζ ↦ R + A cosh(c (F - ζ))`.

## Main results

* `exteriorActivator_ode`: the layer profile solves `u'' = c² (u - R)`, which is the exterior
  activator equation with `c = √ρ η`.
* `abs_exteriorActivator_sub_le`: it stays within `|A| cosh(c (F - ζ))` of `R`, so when
  `|A| cosh(c F) = o(1)`, as the source's bound on `A` gives, `u = R` to leading order.
* `transverse_deriv_eq_zero_of_no_flux`: a transversally harmonic inhibitor with no flux at the
  outer wall has vanishing transverse derivative throughout the layer, in particular at `Γ`.

## References

* A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, "Isolating Patterns in Open
  Reaction–Diffusion Systems", *Bulletin of Mathematical Biology* 83 (2021), 82,
  <https://doi.org/10.1007/s11538-021-00913-4>, Section 2.1, equations (1)–(12), and
  Section 2.2.
-/

open MeasureTheory Real Set

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakLaplacianOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (MemNeumannH2 IsSmoothBoundedDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH10On)

@[expose] public section

namespace Domains.Biology.PatternFormation.HeterogeneousMediumBoundary

/-- **Steady state of the reduced activator–inhibitor problem with mixed boundary conditions.**
On a planar domain `Ω`, the activator `u` and the inhibitor `v` satisfy `Δu + f(u, v) = 0` and
`D Δv + g(u, v) = 0` weakly, `u = R` on `∂Ω` in the weak sense `u - R ∈ H¹₀(Ω)`
(`PoissonDirichlet.MemH10On`), which also makes `u` an `H¹(Ω)` function, and `v` lies in the
Neumann class of `Ω`, whose Green identity against test functions that do not vanish on `∂Ω`
is the weak form of `∇v · n = 0`.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1 (the reduced problem and its mixed boundary conditions). -/
def IsReducedSteadyState (f g : ℝ → ℝ → ℝ) (D R : ℝ) (Ω : Set (E 2)) (u v : E 2 → ℝ) : Prop :=
  (∃ Lu : E 2 → ℝ, IsWeakLaplacianOn Ω u Lu ∧
      ∀ᵐ x ∂volume.restrict Ω, Lu x + f (u x) (v x) = 0) ∧
    (∃ Lv : E 2 → ℝ, IsWeakLaplacianOn Ω v Lv ∧
      ∀ᵐ x ∂volume.restrict Ω, D * Lv x + g (u x) (v x) = 0) ∧
    MemH10On Ω (fun x => u x - R) ∧
    MemNeumannH2 Ω v

/-- **Steady state of the heterogeneous problem.** On the larger domain `Ω̃`, the activator
and the inhibitor satisfy the reaction kinetics `f`, `g` inside `Ω` and, outside it, the
relaxation of the activator to the level `R` at rate `ρ` and the slow inhibitor kinetics `g₂`,
with homogeneous Neumann conditions on `∂Ω̃`.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1, the heterogeneous system (1)–(2) at steady state. -/
def IsHeterogeneousSteadyState (f g g₂ : ℝ → ℝ → ℝ) (D R ρ : ℝ) (Ω Ωt : Set (E 2))
    (u v : E 2 → ℝ) : Prop :=
  (∃ Lu : E 2 → ℝ, IsWeakLaplacianOn Ωt u Lu ∧
      (∀ᵐ x ∂volume.restrict Ω, Lu x + f (u x) (v x) = 0) ∧
      ∀ᵐ x ∂volume.restrict (Ωt \ Ω), Lu x + ρ * (R - u x) = 0) ∧
    (∃ Lv : E 2 → ℝ, IsWeakLaplacianOn Ωt v Lv ∧
      (∀ᵐ x ∂volume.restrict Ω, D * Lv x + g (u x) (v x) = 0) ∧
      ∀ᵐ x ∂volume.restrict (Ωt \ Ω), D * Lv x + g₂ (u x) (v x) = 0) ∧
    MemNeumannH2 Ωt u ∧ MemNeumannH2 Ωt v

/-- **Activator profile across the exterior layer**, `ζ ↦ R + A cosh(c (F - ζ))`: the general
solution of the exterior activator equation that is even about the outer wall `ζ = F`, with
`c = √ρ η` the rescaled relaxation rate.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1 (the exterior solution `u = R + A cosh(ρ^{1/2} η (F - ζ))`). -/
noncomputable def exteriorActivator (R A c F : ℝ) (ζ : ℝ) : ℝ := R + A * cosh (c * (F - ζ))

/-- **The derivative of the layer profile**, `u'(ζ) = -A c sinh(c (F - ζ))`. -/
theorem hasDerivAt_exteriorActivator (R A c F ζ : ℝ) :
    HasDerivAt (exteriorActivator R A c F) (-(A * c) * sinh (c * (F - ζ))) ζ := by
  have h1 : HasDerivAt (fun y : ℝ => c * (F - y)) (-c) ζ := by
    simpa using ((hasDerivAt_const ζ F).sub (hasDerivAt_id ζ)).const_mul c
  have h2 := (Real.hasDerivAt_cosh (c * (F - ζ))).comp ζ h1
  have h3 : HasDerivAt (exteriorActivator R A c F) (A * (sinh (c * (F - ζ)) * -c)) ζ :=
    (h2.const_mul A).const_add R
  convert h3 using 1
  ring

/-- The derivative of the layer profile as a function. -/
theorem deriv_exteriorActivator (R A c F : ℝ) :
    deriv (exteriorActivator R A c F) = fun ζ => -(A * c) * sinh (c * (F - ζ)) :=
  funext fun ζ => (hasDerivAt_exteriorActivator R A c F ζ).deriv

/-- **The layer profile solves the exterior activator equation.** `u'' = c² (u - R)`, which is
`u'' + η² ρ (R - u) = 0` for `c = √ρ η`.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1. -/
theorem exteriorActivator_ode (R A c F ζ : ℝ) :
    HasDerivAt (fun s => deriv (exteriorActivator R A c F) s)
      (c ^ 2 * (exteriorActivator R A c F ζ - R)) ζ := by
  rw [deriv_exteriorActivator, show c ^ 2 * (exteriorActivator R A c F ζ - R) =
      -(A * c) * (cosh (c * (F - ζ)) * -c) by simp only [exteriorActivator]; ring]
  have h1 : HasDerivAt (fun y : ℝ => c * (F - y)) (-c) ζ := by
    simpa using ((hasDerivAt_const ζ F).sub (hasDerivAt_id ζ)).const_mul c
  have h2 := (Real.hasDerivAt_sinh (c * (F - ζ))).comp ζ h1
  simpa [Function.comp] using h2.const_mul (-(A * c))

/-- **The layer profile stays near the exterior level.** `|u(ζ) - R| ≤ |A| cosh(c (F - ζ))`,
which leaves `u = R` to leading order across the layer exactly when
`|A| cosh(c F) = o(1)`, as the source's bound on the amplitude gives.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1 (the bound on `A` from bounded flux at `Γ`). -/
theorem abs_exteriorActivator_sub_le (R A c F ζ : ℝ) :
    |exteriorActivator R A c F ζ - R| ≤ |A| * cosh (c * (F - ζ)) := by
  have h : exteriorActivator R A c F ζ - R = A * cosh (c * (F - ζ)) := by
    simp [exteriorActivator]
  rw [h, abs_mul, abs_of_pos (Real.cosh_pos _)]

/-- **The inhibitor has no transverse flux across the layer.** If the transverse derivative `w`
of the inhibitor is continuous on `[a, b]`, has derivative `0` on `[a, b)` — the layer equation
`v'' = 0` — and vanishes at the outer wall `b`, then it vanishes throughout, in particular at
the interface `a`: the no-flux condition at the outer wall transports to `Γ`.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.2 (the inhibitor across the slender layer). -/
theorem transverse_deriv_eq_zero_of_no_flux {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn w (Icc a b)) (hderiv : ∀ s ∈ Ico a b, HasDerivWithinAt w 0 (Ici s) s)
    (hwall : w b = 0) : ∀ s ∈ Icc a b, w s = 0 := by
  have hconst : ∀ s ∈ Icc a b, w s = w a :=
    constant_of_has_deriv_right_zero hcont hderiv
  have ha : w a = 0 := by
    have := hconst b ⟨hab, le_rfl⟩
    rw [hwall] at this
    exact this.symm
  intro s hs
  rw [hconst s hs, ha]

/-- **The layer profile has no flux at the outer wall.** The homogeneous Neumann condition on
`∂Ω̃` holds for `exteriorActivator` by construction, since it is even about `ζ = F`.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1 (the no-flux condition at the outer boundary). -/
theorem deriv_exteriorActivator_outer (R A c F : ℝ) :
    deriv (exteriorActivator R A c F) F = 0 := by
  rw [deriv_exteriorActivator]
  simp

/-- **The interface value is the interface flux divided by `c tanh(c F)`.** Writing the layer
profile in terms of its flux at the interface `ζ = 0` gives
`u(0) - R = -u'(0) / (c tanh(c F))`, the relation from which the source reads off the size of
the layer amplitude.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1 (bounded flux at `Γ` bounds `A`). -/
theorem interface_sub_eq (R A : ℝ) {c F : ℝ} (hc : c ≠ 0) (hF : sinh (c * F) ≠ 0) :
    exteriorActivator R A c F 0 - R =
      -(deriv (exteriorActivator R A c F) 0) / (c * tanh (c * F)) := by
  have hcosh : cosh (c * F) ≠ 0 := (Real.cosh_pos _).ne'
  rw [deriv_exteriorActivator, Real.tanh_eq_sinh_div_cosh]
  simp only [exteriorActivator, sub_zero]
  field_simp
  ring

/-- **A bounded interface flux pins the activator to the exterior level.** If the flux at the
interface is at most `M` in absolute value then `|u(0) - R| ≤ M / (c tanh(c F))`. With
`c = √ρ η` this is `O(1 / (√ρ η))`, and `O(ρ^{-1/2})` when the rescaled interface flux is
itself `M = O(η)`: to leading order the activator takes the value `R` on `Γ`, the page's
Dirichlet condition.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, *Bull. Math. Biol.*
83 (2021), 82, Section 2.1. -/
theorem abs_interface_sub_le_of_flux_le {R A c F M : ℝ} (hc : 0 < c) (hF : 0 < F)
    (hflux : |deriv (exteriorActivator R A c F) 0| ≤ M) :
    |exteriorActivator R A c F 0 - R| ≤ M / (c * tanh (c * F)) := by
  have hsinh : 0 < sinh (c * F) := Real.sinh_pos_iff.2 (by positivity)
  have htanh : 0 < tanh (c * F) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh (Real.cosh_pos _)
  have hden : 0 < c * tanh (c * F) := mul_pos hc htanh
  rw [interface_sub_eq R A hc.ne' hsinh.ne', abs_div, abs_of_pos hden, abs_neg]
  gcongr

end Domains.Biology.PatternFormation.HeterogeneousMediumBoundary
