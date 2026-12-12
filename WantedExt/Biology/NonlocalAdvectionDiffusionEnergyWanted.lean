/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Continuity, dissipation and limits of the nonlocal interaction energy

The target statements use the energy of Giunta–Hillen–Lewis–Potts and the original periodic
advection–diffusion equation. The derivative statements concern positive times, where the
solution is classical; the infinite-time statement keeps the integrable initial data as an `L¹`
trace at zero and assumes no classical initial profile or finite initial entropy.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.NonlocalAdvectionDiffusionEnergyWanted

open MeasureTheory Filter
open Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy
open WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted
open scoped Topology ENNReal

variable {n N : ℕ}

/-- For positive side lengths and an even, periodic `L¹` kernel, the energy is continuous on
continuous, positive periodic profiles, for uniform convergence on the period box. The
`Fin N` product uniformity gives the uniform norm over all species; the formulation uses
arbitrary filters. No normalization or nonnegativity of the `L¹` kernel is required here.

The positivity of the side lengths and diffusion rates, the periodicity, evenness and
integrability of the kernel, and the symmetry of the interaction coefficients are the page's
standing assumptions, kept although the statement does not use them. The energy reads the
kernel only on the period box. Continuity uses neither the sign of the diffusion rates nor the
symmetry of the coefficients, and by the source's Remark 1 it holds for every integrable
kernel. By Lean's conventions, a box with a nonpositive side is empty or null, so that every
energy is zero, and a kernel that is not integrable on the box makes its convolution with every
continuous positive periodic profile zero.

Source: Giunta, Hillen, Lewis and Potts, J. Math. Biol. 85 (2022), article 56, §3, Proposition 1
and Remark 1, p. 8, doi:10.1007/s00285-022-01824-1. -/
theorem_wanted interactionEnergy_uniform_continuous {ι : Type*} {l : Filter ι}
    (L : Fin n → ℝ) (_hL : ∀ h, 0 < L h) (K : Space n → ℝ)
    (_hKper : IsPeriodic L K) (_hKeven : Function.Even K) (_hK : IntegrableOn K (periodBox L))
    (D : Fin N → ℝ) (_hD : ∀ i, 0 < D i) (γ : Matrix (Fin N) (Fin N) ℝ)
    (_hγ : ∀ i j, γ i j = γ j i) (u : ι → Space n → Fin N → ℝ) (v : Space n → Fin N → ℝ)
    (hu : ∀ k, Continuous (u k) ∧ IsPeriodic L (u k) ∧ ∀ x i, 0 < u k x i)
    (hv : Continuous v ∧ IsPeriodic L v ∧ ∀ x i, 0 < v x i)
    (hlim : TendstoUniformlyOn u v l (periodBox L)) :
    Tendsto (fun k => interactionEnergy L K D γ (u k)) l (nhds (interactionEnergy L K D γ v))

noncomputable def entropySpikeProfile (m : ℕ) (x : ℝ) : ℝ :=
  1 - 1 / (m : ℝ) +
    (Set.Icc (0 : ℝ) (Real.exp (-(m : ℝ)) / (m : ℝ))).indicator
      (fun _ => Real.exp (m : ℝ)) x

/-- In the one-species case with diffusion coefficient one and no interaction on the unit
circle, the energy is `∫ u log u`. The page's positive spike profile (for `m ≥ 2`) restricts to
`1 - 1/m + exp(m) * 1_[0, exp(-m)/m]` on `[0,1]`. Its `L¹` distance to one tends to zero and
its entropy tends to one, not the entropy zero of the constant profile one. The integrals
ignore the choice of endpoint representative on the circle.

The source does not prove this statement. The spike is the graph page's example accompanying
Giunta et al., §3, Proposition 1; it addresses `L¹` convergence among integrable profiles. The
second clause, added here, records that continuity at the constant profile one fails for `L¹`
convergence even among continuous positive periodic profiles. -/
theorem_wanted nonlocalEntropy_not_l1_continuous :
    (Tendsto (fun m => ∫ x in Set.Icc (0 : ℝ) 1, |entropySpikeProfile m x - 1|) atTop (nhds 0) ∧
      Tendsto (fun m => ∫ x in Set.Icc (0 : ℝ) 1,
        entropySpikeProfile m x * Real.log (entropySpikeProfile m x)) atTop (nhds 1)) ∧
    ¬ (∀ w : ℕ → ℝ → ℝ,
      (∀ m, Continuous (w m) ∧ Function.Periodic (w m) 1 ∧ ∀ x, 0 < w m x) →
      Tendsto (fun m => ∫ x in Set.Icc (0 : ℝ) 1, |w m x - 1|) atTop (nhds 0) →
      Tendsto (fun m => ∫ x in Set.Icc (0 : ℝ) 1, w m x * Real.log (w m x)) atTop (nhds 0))

/-- Let `u(t, x)` be a positive classical trajectory of the periodic nonlocal PDE: for every
`t ≥ 0`, each `u_i(t, ·)` is positive and periodic under the lattice of side lengths `L`; `u`
is jointly `C¹` in `(t, x)` for `t > 0`; each `u_i(t, ·)` is `C²` for `t > 0`; and for `t > 0`
it solves `∂_t u_i = D_i Δu_i + ∇·(u_i ∑_j γ_ij ∇(K * u_j))`, with `K * u_j` the convolution
over one period box. Nothing else is required at `t = 0`. Then at each positive time the mass
`∫ u_i(t, ·)` over the period box has derivative zero. Suppose moreover that each `u_i(0, ·)`
is integrable on the box and that `∫ |u_i(t, ·) - u_i(0, ·)|` over the box tends to zero as
`t` decreases to zero. Then for every `t ≥ 0` the mass equals the integral of the initial
density `u_i(0, ·)`. The interaction coefficients need not be symmetric for conservation of
mass.

The positive side lengths and diffusion rates and the normalized, even, nonnegative, periodic
detection kernel are the page's standing assumptions, kept although the statement does not
use them. Mass is conserved for every real `D_i`, since `∫ D_i Δu_i = 0` over a period, and
for every integrable kernel, since the nonlocal flux is then periodic and continuously
differentiable. By Lean's conventions, a kernel that is not integrable on the box makes the
convolution zero, and a box with a nonpositive side is empty or null, so that every mass is
zero.

Source: Giunta et al., J. Math. Biol. 85 (2022), article 56, §2, Eqs. (4)–(5), p. 5,
doi:10.1007/s00285-022-01824-1. -/
theorem_wanted nonlocalAdvectionDiffusion_mass_conserved
    (L : Fin n → ℝ) (_hL : ∀ h, 0 < L h) (K : Space n → ℝ) (_hK : IsDetectionKernel L K)
    (D : Fin N → ℝ) (_hD : ∀ i, 0 < D i) (γ : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → Space n → Fin N → ℝ) (hu : IsPositiveClassicalTrajectory L K D γ u) :
    (∀ t : ℝ, 0 < t → ∀ i, HasDerivAt (fun s => ∫ x in periodBox L, u s x i) 0 t) ∧
    (HasInitialL1Trace L u → ∀ t : ℝ, 0 ≤ t → ∀ i,
      (∫ x in periodBox L, u t x i) = ∫ x in periodBox L, u 0 x i)

/-- For positive side lengths and diffusion rates, symmetric interaction coefficients,
a normalized even nonnegative periodic detection kernel, and a positive classical
trajectory of the nonlocal PDE, the time derivative at positive times has divergence form
`div(u_i ∇f_i)`, where `f_i = D_i ln(u_i) + ∑_j γ_ij K*u_j`. The energy derivative is
`-∫ ∑_i u_i ‖∇f_i‖² ≤ 0`. Equality holds exactly when each `∇f_i` vanishes everywhere,
and exactly when the corresponding spatial profile is a steady state of the original
PDE. Energy is nonincreasing at positive times, and a positive temporal period forces
constancy of the trajectory at those times. Positivity of the trajectory is assumed;
no general positivity or global existence theorem is claimed here.

A positive classical trajectory is a family `u(t, x)` such that, for every `t ≥ 0`, each
`u_i(t, ·)` is positive and periodic under the lattice of side lengths `L`; `u` is jointly `C¹`
in `(t, x)` for `t > 0`; each `u_i(t, ·)` is `C²` for `t > 0`; and for `t > 0` it solves
`∂_t u_i = D_i Δu_i + ∇·(u_i ∑_j γ_ij ∇(K * u_j))`, with `K * u_j` the convolution over one
period box. Nothing else is required at `t = 0`.

The positivity of the diffusion rates is the page's standing assumption, kept although the
statement does not use it: every conjunct holds for every real `D_i`, since
`D_i Δu_i = ∇·(u_i ∇(D_i ln u_i))` and the sign of the dissipation uses only `u_i > 0`.

Source: Giunta et al., J. Math. Biol. 85 (2022), article 56, §3, Eq. (15), Proposition 2,
Eqs. (22)–(27), and Remark 2, pp. 7–11, doi:10.1007/s00285-022-01824-1. -/
theorem_wanted interactionEnergy_dissipation
    (L : Fin n → ℝ) (hL : ∀ h, 0 < L h) (K : Space n → ℝ) (hK : IsDetectionKernel L K)
    (D : Fin N → ℝ) (_hD : ∀ i, 0 < D i) (γ : Matrix (Fin N) (Fin N) ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u : ℝ → Space n → Fin N → ℝ)
    (hu : IsPositiveClassicalTrajectory L K D γ u) :
    (∀ t : ℝ, 0 < t →
      (∀ x i, HasDerivAt (fun s => u s x i) (gradientFlowRHS L K D γ (u t) x i) t) ∧
      HasDerivAt (fun s => interactionEnergy L K D γ (u s))
        (-energyDissipation L K D γ (u t)) t ∧
      -energyDissipation L K D γ (u t) ≤ 0 ∧
      (energyDissipation L K D γ (u t) = 0 ↔
        ∀ x i, gradient (fun y => chemicalPotential L K D γ (u t) y i) x = 0) ∧
      (energyDissipation L K D γ (u t) = 0 ↔
        ∀ x i, nonlinearRHS L K D γ (fun y j => (u t y j : ℂ)) x i = 0)) ∧
    AntitoneOn (fun t => interactionEnergy L K D γ (u t)) (Set.Ioi 0) ∧
    (∀ τ : ℝ, 0 < τ → (∀ t : ℝ, 0 < t → u (t + τ) = u t) →
      ∀ s t : ℝ, 0 < s → 0 < t → u s = u t)

/-- For positive side lengths and diffusion rates, symmetric interactions, and a normalized
even nonnegative periodic detection kernel with finite essential supremum on the period box,
the energy of a positive classical trajectory starting from integrable initial data is
bounded below at positive times. As time tends to infinity it tends to the infimum of those
energy values. This is convergence of the real energy, not of the density profile. No
smoothness or finite entropy is required at time zero.

A positive classical trajectory is a family `u(t, x)` such that, for every `t ≥ 0`, each
`u_i(t, ·)` is positive and periodic under the lattice of side lengths `L`; `u` is jointly `C¹`
in `(t, x)` for `t > 0`; each `u_i(t, ·)` is `C²` for `t > 0`; and for `t > 0` it solves
`∂_t u_i = D_i Δu_i + ∇·(u_i ∑_j γ_ij ∇(K * u_j))`, with `K * u_j` the convolution over one
period box. Nothing else is required at `t = 0`. It starts from integrable initial data: each
`u_i(0, ·)` is integrable on the period box, and `∫ |u_i(t, ·) - u_i(0, ·)|` over the box
tends to zero as `t` decreases to zero.

The integrable initial data, assumed in the page's item 3 and the source's Propositions 3–4,
and the positive side lengths of the page's torus are standing assumptions, kept although the
statement does not use them. The lower bound needs only the masses at positive times, which are
constant there and finite, and by Lean's conventions a box with a nonpositive side is empty or
null, so that every energy is zero.

Source: Giunta et al., J. Math. Biol. 85 (2022), article 56, §3, Propositions 3–4 and
Eqs. (28)–(31), pp. 11–12, doi:10.1007/s00285-022-01824-1. -/
theorem_wanted interactionEnergy_bounded_below_and_converges
    (L : Fin n → ℝ) (_hL : ∀ h, 0 < L h) (K : Space n → ℝ) (hK : IsDetectionKernel L K)
    (hKbounded : MemLp K ∞ (volume.restrict (periodBox L)))
    (D : Fin N → ℝ) (hD : ∀ i, 0 < D i) (γ : Matrix (Fin N) (Fin N) ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u : ℝ → Space n → Fin N → ℝ)
    (hu : IsPositiveClassicalTrajectory L K D γ u) (_htrace : HasInitialL1Trace L u) :
    let E := fun t => interactionEnergy L K D γ (u t)
    let values := E '' Set.Ioi (0 : ℝ)
    BddBelow values ∧ Tendsto E atTop (nhds (sInf values))

end WantedExt.Biology.NonlocalAdvectionDiffusionEnergyWanted
