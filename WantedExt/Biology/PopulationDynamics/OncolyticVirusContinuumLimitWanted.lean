/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.OncolyticVirusContinuumLimit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Basic

/-!
# The continuum limits of the on-lattice oncolytic virus model

Morselli, Delitala and Frascoli pass from their lattice model to two continuum models by
expanding the one-step update in Taylor series, dividing by the time step and letting
$\tau, \delta \to 0$ with $\delta^2/(2\tau) \to D$. Undirected movement gives a
reaction-diffusion system and pressure-driven movement a local cross-diffusion system. Their
derivation is formal: no convergence theorem is proved, and what it establishes is that the
scheme is consistent with those systems, that is, that inserting smooth functions into the
scheme leaves a residual that vanishes in the limit relative to $\tau$. The statements below
say exactly that, for smooth densities sampled on the lattice, in the one-dimensional case of
the source's Eqs. (5) and (7) and in the two-dimensional case of its Remarks 1 and 2, where the
four-neighbour walk needs $\delta^2/(4\tau) \to D$.

No statement here asserts that the solutions of the scheme converge to the solutions of the
limiting systems; the source does not prove that, and this module does not state it.

The scheme and the limiting systems are
`Domains.Biology.PopulationDynamics.OncolyticVirusContinuumLimit`.

## References

* D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for spatial
  dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85 (2023),
  article 92, <https://doi.org/10.1007/s11538-023-01192-x>, PMCID PMC10471645: Section 2 with
  Eqs. (2)–(7) and Remarks 1 and 2, and Appendix A (Eqs. (14) and (15) and the two limits).
-/

@[expose] public section

namespace WantedExt.Biology.PopulationDynamics.OncolyticVirusContinuumLimitWanted

open Filter Topology
open Domains.Biology.PopulationDynamics.OncolyticVirusContinuumLimit

/-- A scaling of the lattice: time steps and space steps that tend to $0$ with
$\delta_n^2/(c\tau_n) \to D$, the regime in which the source passes to the limit. The constant
$c$ is $2$ on the line and $4$ in the plane.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Section 2.2 and Remark 1. -/
def IsScaling (c D : ℝ) (τ δ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < τ n) ∧ (∀ n, 0 < δ n) ∧ Tendsto τ atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
    Tendsto (fun n => δ n ^ 2 / (c * τ n)) atTop (𝓝 D)

/-! ### One space dimension -/

/-- **Continuum limit of the model with undirected movement** (Morselli, Delitala and
Frascoli, Eq. (5)). Let $u$ and $i$ be twice continuously differentiable functions of time and
space, let $D > 0$, and let $\tau_n, \delta_n \to 0$ with $\delta_n^2/(2\tau_n) \to D$. Then
the one-step update of the lattice model with the unbiased random walk, applied at a point to
the values of $u$ and $i$ there and at the two neighbouring sites, differs from the value of
$u$ by $\tau_n$ times a quantity that tends to the right-hand side of

$$\partial_t u = D_u \partial_{xx} u + p u\Bigl(1 - \frac{u + i}{K}\Bigr) - \frac{\beta}{K}ui,
\qquad D_u = \theta_u D,$$

and likewise for the infected cells and $\partial_t i = D_i \partial_{xx} i + \beta u i/K - qi$
with $D_i = \theta_i D$. This is the consistency of the scheme with the system, which is what
the source's formal derivation establishes; it does not assert that solutions of the scheme
converge to solutions of the system.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Section 2.2, Eqs. (4) and (5), with Appendix A, Eqs. (14) and (15), whose
Taylor expansions assume $u$ and $i$ of class $C^2$. -/
theorem_wanted tendsto_undirected_quotient (m : Params) (D : ℝ) (hD : 0 < D)
    (τ δ : ℕ → ℝ) (hscale : IsScaling 2 D τ δ)
    (U I : ℝ → ℝ → ℝ) (hU : ContDiff ℝ 2 fun z : ℝ × ℝ => U z.1 z.2)
    (hI : ContDiff ℝ 2 fun z : ℝ × ℝ => I z.1 z.2) (t x : ℝ) :
    Tendsto (fun n =>
        (uNext m (Params.undirectedWeight m.θu) (τ n)
            (U t (x - δ n)) (U t x) (U t (x + δ n))
            (I t (x - δ n)) (I t x) (I t (x + δ n)) - U t x) / τ n)
      atTop (𝓝 (undirectedLimitU m D U I t x)) ∧
    Tendsto (fun n =>
        (iNext m (Params.undirectedWeight m.θu) (Params.undirectedWeight m.θi) (τ n)
            (U t (x - δ n)) (U t x) (U t (x + δ n))
            (I t (x - δ n)) (I t x) (I t (x + δ n)) - I t x) / τ n)
      atTop (𝓝 (undirectedLimitI m D U I t x))

/-- **Continuum limit of the model with pressure-driven movement** (Morselli, Delitala and
Frascoli, Eq. (7)). Under the hypotheses of the undirected case, with the movement
probabilities $\theta_k(\rho_j - \rho_{j\pm1})_+/(2K)$ in place of $\theta_k/2$, the normalized
one-step increments tend to the right-hand sides of the local cross-diffusion system

$$\partial_t u = \frac{D_u}{K}\partial_x\bigl[u\,\partial_x(u + i)\bigr]
+ p u\Bigl(1 - \frac{u + i}{K}\Bigr) - \frac{\beta}{K}ui, \qquad
\partial_t i = \frac{D_i}{K}\partial_x\bigl[i\,\partial_x(u + i)\bigr]
+ \frac{\beta}{K}ui - qi,$$

with $D_u = \theta_u D$ and $D_i = \theta_i D$. As in the undirected case this is consistency,
not convergence of the solutions.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Section 2.3, Eqs. (6) and (7), with Appendix A, the pressure-driven case,
whose expansion of $(\rho_j - \rho_{j\pm1})_+$ assumes $u$ and $i$ of class $C^2$. -/
theorem_wanted tendsto_pressure_quotient (m : Params) (D : ℝ) (hD : 0 < D)
    (τ δ : ℕ → ℝ) (hscale : IsScaling 2 D τ δ)
    (U I : ℝ → ℝ → ℝ) (hU : ContDiff ℝ 2 fun z : ℝ × ℝ => U z.1 z.2)
    (hI : ContDiff ℝ 2 fun z : ℝ × ℝ => I z.1 z.2) (t x : ℝ) :
    Tendsto (fun n =>
        (uNext m (m.pressureWeight m.θu) (τ n)
            (U t (x - δ n)) (U t x) (U t (x + δ n))
            (I t (x - δ n)) (I t x) (I t (x + δ n)) - U t x) / τ n)
      atTop (𝓝 (pressureLimitU m D U I t x)) ∧
    Tendsto (fun n =>
        (iNext m (m.pressureWeight m.θu) (m.pressureWeight m.θi) (τ n)
            (U t (x - δ n)) (U t x) (U t (x + δ n))
            (I t (x - δ n)) (I t x) (I t (x + δ n)) - I t x) / τ n)
      atTop (𝓝 (pressureLimitI m D U I t x))

/-! ### Two space dimensions -/

/-- **Continuum limit in the plane, with undirected movement** (Morselli, Delitala and
Frascoli, Remark 1). On the planar lattice a cell moves to one of its four neighbours with
probability $\theta_k/4$, and the scaling is $\delta_n^2/(4\tau_n) \to D$. For twice
continuously differentiable $u$ and $i$ of time and the two space variables, the normalized
one-step increments then tend to the right-hand sides of the same reaction-diffusion system as
on the line, with $\partial_{xx}$ replaced by the Laplacian:

$$\partial_t u = D_u \Delta u + p u\Bigl(1 - \frac{u + i}{K}\Bigr) - \frac{\beta}{K}ui, \qquad
\partial_t i = D_i \Delta i + \frac{\beta}{K}ui - qi,$$

with $D_u = \theta_u D$ and $D_i = \theta_i D$. As on the line this is consistency of the
scheme, not convergence of its solutions. The source states the planar case as a remark,
giving the movement probabilities and the scaling and leaving the expansions to the reader.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Remark 1, with Section 2.2 (Eqs. (4) and (5)) and Appendix A for the
expansions it refers to. -/
theorem_wanted tendsto_undirected_quotient_2D (m : Params) (D : ℝ) (hD : 0 < D)
    (τ δ : ℕ → ℝ) (hscale : IsScaling 4 D τ δ)
    (U I : ℝ → ℝ → ℝ → ℝ)
    (hU : ContDiff ℝ 2 fun z : ℝ × ℝ × ℝ => U z.1 z.2.1 z.2.2)
    (hI : ContDiff ℝ 2 fun z : ℝ × ℝ × ℝ => I z.1 z.2.1 z.2.2) (t x y : ℝ) :
    Tendsto (fun n =>
        (uNext2D m (Params.undirectedWeight2D m.θu) (τ n)
            (neighbours2D U t x y (δ n)) (U t x y)
            (neighbours2D I t x y (δ n)) (I t x y) - U t x y) / τ n)
      atTop (𝓝 (undirectedLimitU2D m D U I t x y)) ∧
    Tendsto (fun n =>
        (iNext2D m (Params.undirectedWeight2D m.θu) (Params.undirectedWeight2D m.θi)
            (τ n) (neighbours2D U t x y (δ n)) (U t x y)
            (neighbours2D I t x y (δ n)) (I t x y) - I t x y) / τ n)
      atTop (𝓝 (undirectedLimitI2D m D U I t x y))

/-- **Continuum limit in the plane, with pressure-driven movement** (Morselli, Delitala and
Frascoli, Remark 2). On the planar lattice a cell moves to the neighbour at $j + e$ with
probability $\theta_k(\rho_j - \rho_{j+e})_+/(4\bar P)$, and the scaling is again
$\delta_n^2/(4\tau_n) \to D$. For twice continuously differentiable $u$ and $i$, the
normalized one-step increments tend to the right-hand sides of the planar cross-diffusion
system

$$\partial_t u = \frac{D_u}{K}\nabla\cdot\bigl[u\,\nabla(u + i)\bigr]
+ p u\Bigl(1 - \frac{u + i}{K}\Bigr) - \frac{\beta}{K}ui, \qquad
\partial_t i = \frac{D_i}{K}\nabla\cdot\bigl[i\,\nabla(u + i)\bigr] + \frac{\beta}{K}ui - qi,$$

with $D_u = \theta_u D$ and $D_i = \theta_i D$. As before this is consistency, not convergence
of the solutions, and the source states the planar case as a remark.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Remark 2, with Section 2.3 (Eqs. (6) and (7)) and Appendix A for the
expansions it refers to. -/
theorem_wanted tendsto_pressure_quotient_2D (m : Params) (D : ℝ) (hD : 0 < D)
    (τ δ : ℕ → ℝ) (hscale : IsScaling 4 D τ δ)
    (U I : ℝ → ℝ → ℝ → ℝ)
    (hU : ContDiff ℝ 2 fun z : ℝ × ℝ × ℝ => U z.1 z.2.1 z.2.2)
    (hI : ContDiff ℝ 2 fun z : ℝ × ℝ × ℝ => I z.1 z.2.1 z.2.2) (t x y : ℝ) :
    Tendsto (fun n =>
        (uNext2D m (m.pressureWeight2D m.θu) (τ n)
            (neighbours2D U t x y (δ n)) (U t x y)
            (neighbours2D I t x y (δ n)) (I t x y) - U t x y) / τ n)
      atTop (𝓝 (pressureLimitU2D m D U I t x y)) ∧
    Tendsto (fun n =>
        (iNext2D m (m.pressureWeight2D m.θu) (m.pressureWeight2D m.θi) (τ n)
            (neighbours2D U t x y (δ n)) (U t x y)
            (neighbours2D I t x y (δ n)) (I t x y) - I t x y) / τ n)
      atTop (𝓝 (pressureLimitI2D m D U I t x y))

end WantedExt.Biology.PopulationDynamics.OncolyticVirusContinuumLimitWanted
