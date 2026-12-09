/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Perceptual kernels and nonlocal resource-perception advection -/

@[expose] public section

namespace WantedExt.Biology.PerceptualResourceAdvectionWanted

open MeasureTheory Filter
open scoped Topology NNReal

/-- The top-hat density on the real line, for positive perceptual range: equal to $1/(2R)$ on
$[-R,R]$ and $0$ elsewhere. -/
noncomputable def topHatKernel (R z : ℝ) : ℝ :=
  if z ∈ Set.Icc (-R) R then 1 / (2 * R) else 0

/-- The centered Gaussian density with standard deviation `R`, for `R > 0`.
Its variance parameter in Mathlib is `R²`. -/
noncomputable def gaussianKernel (R z : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 ⟨R ^ 2, sq_nonneg R⟩ z

/-- The exponential detection density on the real line, for positive perceptual range:
$e^{-\lvert z\rvert/R}/(2R)$. -/
noncomputable def exponentialKernel (R z : ℝ) : ℝ :=
  Real.exp (-|z| / R) / (2 * R)

/-- Candidate data for the one-dimensional nonlocal perception model: the domain
$\Omega \subseteq \mathbb R$, the range $R \ge 0$, the diffusivity $d$, the strength $\gamma$, the
kernel family $g(r, z)$, the resource $m$, the population $u$, the perceived resource $h$, the
general potential $a$ and the perceived potential $b$.
Fields use the order `(space, time)`; the kernel family uses `(range, displacement)`.
The general potential's perceived field is `b`. -/
structure ModelData where
  Ω : Set ℝ
  R : ℝ≥0
  d : ℝ
  γ : ℝ
  g : ℝ → ℝ → ℝ
  m : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  h : ℝ → ℝ → ℝ
  a : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ

/-- **Nonlocal perceived-potential advection-diffusion model with no-flux boundaries.** The missing
data is a model predicate, specified by an exact characterization; no existence or uniqueness of
population solutions is asserted.

A detection family is nonnegative, symmetric, normalized on the spatial domain, and
non-increasing in distance. Concentration to Dirac at zero is weak convergence
against every bounded continuous real test function, as the range tends to zero
from above. Ordinary densities and the displayed model use positive range;
`R = 0` denotes the limiting Dirac measure, not a density obtained by division by
zero. The three real-line densities above are examples, not restrictions on `g`.

The kernel is defined on the ambient displacement line; normalization on `Ω`
follows the domain convention in the model. No translation invariance of
integrals restricted to `Ω` is asserted.

Resource and general-potential perception are domain integrals. Population movement
uses the general perceived potential `b`: diffusion minus the derivative of
`γ * u * ∂ₓb`. Thus the attractive drift `γ * ∂ₓb` acts on the population itself.
The resource model is the exact instance `a := m`, `b := h`, including its spatial
derivatives and boundary traces. No-flux uses one-sided derivatives on the closure
at finite boundary points. Initial mass one and conservation are recorded separately.
On unbounded domains the conservation clause also specifies mass balance at infinity;
finite boundary conditions alone do not assert it.

An open spatial domain gives the classical interior and boundary interpretation;
nonnegative detection and population densities and nonnegative diffusivity give
the density and diffusion interpretation. Integrability of the displayed
integrands gives the ordinary Lebesgue-integral interpretation. The derivative
conditions specify a classical interpretation on the interior, with boundary
traces, rather than using totalized derivatives where none exist.

Source: H. Wang and Y. Salmaniw, "Open problems in PDE models for knowledge-based
animal movement via nonlocal perception and cognitive mapping", Journal of
Mathematical Biology (2023), Sections 2.1, 3.1 and 5.2.1, equations (2.2)–(2.5)
and (3.1)–(3.7), https://doi.org/10.1007/s00285-023-01905-9. -/
public def_wanted perceptualResourceAdvection :
    { IsModel : ModelData → Prop // (∀ q : ModelData,
      IsModel q ↔
        IsOpen q.Ω ∧
        0 < (q.R : ℝ) ∧ 0 ≤ q.d ∧ 0 < q.γ ∧
        (∀ r : ℝ, 0 < r →
          (∀ z : ℝ, 0 ≤ q.g r z) ∧
          (∀ z : ℝ, q.g r (-z) = q.g r z) ∧
          IntegrableOn (q.g r) q.Ω ∧
          (∫ z in q.Ω, q.g r z) = 1 ∧
          (∀ z w : ℝ, |z| ≤ |w| → q.g r w ≤ q.g r z)) ∧
        (∀ f : ℝ → ℝ, Continuous f →
          (∃ C : ℝ, ∀ z : ℝ, |f z| ≤ C) →
          Tendsto (fun r : ℝ => ∫ z in q.Ω, q.g r z * f z)
            (𝓝[>] (0 : ℝ)) (𝓝 (f 0))) ∧
        (∀ t : ℝ, 0 ≤ t →
          (∀ x ∈ q.Ω, 0 ≤ q.m x t ∧ 0 ≤ q.u x t) ∧
          IntegrableOn (fun x => q.u x t) q.Ω ∧
          (∀ x ∈ q.Ω,
            IntegrableOn (fun y => q.m y t * q.g q.R (x - y)) q.Ω ∧
            q.h x t = ∫ y in q.Ω, q.m y t * q.g q.R (x - y)) ∧
          (∀ x ∈ q.Ω,
            IntegrableOn (fun y => q.a y t * q.g q.R (x - y)) q.Ω ∧
            q.b x t = ∫ y in q.Ω, q.a y t * q.g q.R (x - y))) ∧
        (∀ t : ℝ, 0 < t → ∀ x ∈ interior q.Ω,
          DifferentiableAt ℝ (fun y => q.u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y => q.u y t)) x ∧
          DifferentiableAt ℝ (fun y => q.b y t) x ∧
          DifferentiableAt ℝ
            (fun y => q.u y t * deriv (fun z => q.b z t) y) x ∧
          HasDerivAt (fun s => q.u x s)
            (q.d * deriv (deriv (fun y => q.u y t)) x -
              q.γ * deriv (fun y => q.u y t * deriv (fun z => q.b z t) y) x) t) ∧
        (∀ t : ℝ, 0 < t → ∀ x ∈ frontier q.Ω, ∃ ux bx : ℝ,
          HasDerivWithinAt (fun y => q.u y t) ux (closure q.Ω) x ∧
          HasDerivWithinAt (fun y => q.b y t) bx (closure q.Ω) x ∧
          q.d * ux - q.γ * q.u x t * bx = 0) ∧
        (∫ x in q.Ω, q.u x 0) = 1 ∧
        (∀ t : ℝ, 0 < t →
          (∫ x in q.Ω, q.u x t) = ∫ x in q.Ω, q.u x 0)) ∧
      (∀ q : ModelData, IsModel { q with a := q.m, b := q.h } →
        (∀ t : ℝ, 0 < t → ∀ x ∈ interior q.Ω,
          HasDerivAt (fun s => q.u x s)
            (q.d * deriv (deriv (fun y => q.u y t)) x -
              q.γ * deriv (fun y => q.u y t * deriv (fun z => q.h z t) y) x) t) ∧
        (∀ t : ℝ, 0 < t → ∀ x ∈ frontier q.Ω, ∃ ux hx : ℝ,
          HasDerivWithinAt (fun y => q.u y t) ux (closure q.Ω) x ∧
          HasDerivWithinAt (fun y => q.h y t) hx (closure q.Ω) x ∧
          q.d * ux - q.γ * q.u x t * hx = 0)) }

end WantedExt.Biology.PerceptualResourceAdvectionWanted
