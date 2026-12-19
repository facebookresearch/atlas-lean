/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-!
# The on-lattice agent-based model of oncolytic virus infection and its continuum limits

Morselli, Delitala and Frascoli model a tumour invaded by an oncolytic virus on the lattice
$x_j = j\delta$ with time steps $t_n = n\tau$. The densities of uninfected and infected cells at
the site $x_j$ and the time $t_n$ are $u_j^n$ and $i_j^n$, and the pressure is their sum
$\rho_j^n$. In one step an uninfected cell moves to a neighbouring site, then reproduces with
probability $\tau G(\rho)_+$ or dies with probability $\tau G(\rho)_-$ for the logistic growth
$G(\rho) = p(1 - \rho/K)$, and then becomes infected with probability $\tau\beta i_j^n/K$; an
infected cell moves and then lyses with probability $\tau q$. The movement probability to a
neighbour is $\theta_k/2$ for the unbiased random walk and
$\theta_k(\rho_j^n - \rho_{j\pm1}^n)_+/(2\bar P)$ for movement down the pressure gradient,
$k \in \{u, i\}$, with $\bar P = K$ for the logistic growth.

Mass balance gives the one-step update of the densities, `uNext` and `iNext` here. The source
derives its continuum models from it by Taylor expansion, formally: no convergence theorem is
proved, and the limits are the systems the scheme is consistent with. So the limiting systems
appear here only through their right-hand sides, which the scheme's one-step increments are
compared with; no time derivative of a solution is involved. This module defines the
scheme, the two movement rules and the right-hand sides of the two limiting systems; that the
scheme is consistent with them is stated in
`WantedExt.Biology.PopulationDynamics.OncolyticVirusContinuumLimitWanted`.

## Main definitions

* `Params`: the parameters $p$, $\beta$, $q$, $K$, $\theta_u$, $\theta_i$ of the model;
* `growth`: the logistic growth $G(\rho) = p(1 - \rho/K)$;
* `undirectedWeight`, `pressureWeight`: the movement probabilities of the two rules, as
  functions of the pressure at the departure and arrival sites;
* `moved`: the density at a site after the movement step;
* `uNext`, `iNext`: the densities at the next time step;
* `undirectedLimitU`, `undirectedLimitI`: the right-hand sides of the reaction-diffusion
  system;
* `pressureLimitU`, `pressureLimitI`: the right-hand sides of the local cross-diffusion
  system, written as the divergence form the source gives;
* `undirectedWeight2D`, `pressureWeight2D`, `moved2D`, `uNext2D`, `iNext2D`, `neighbours2D`,
  `laplacian`, `undirectedLimitU2D`, `undirectedLimitI2D`, `pressureLimitU2D`,
  `pressureLimitI2D`: the same on the planar lattice, where a cell moves to one of four
  neighbours (Remarks 1 and 2).

## References

* D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for spatial
  dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85 (2023),
  article 92, <https://doi.org/10.1007/s11538-023-01192-x>, PMCID PMC10471645: Section 2 with
  Eqs. (1)–(7) and Remarks 1 and 2, and Appendix A (the formal derivation, Eqs. (14) and (15)).
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.OncolyticVirusContinuumLimit

/-- **Parameters of the on-lattice oncolytic virus model.** The maximal duplication rate $p$,
the infection rate $\beta$, the lysis rate $q$ of infected cells, the carrying capacity $K$,
which the logistic growth makes equal to the homeostatic pressure $\bar P$, and the movement
parameters $\theta_u$ and $\theta_i$ of the uninfected and infected cells, which lie in
$[0, 1]$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Section 2 with Eqs. (1)–(3). -/
structure Params where
  /-- The maximal duplication rate $p$. -/
  p : ℝ
  /-- The infection rate $\beta$. -/
  β : ℝ
  /-- The lysis rate $q$ of infected cells. -/
  q : ℝ
  /-- The carrying capacity $K$, equal to the homeostatic pressure. -/
  K : ℝ
  /-- The movement parameter $\theta_u$ of uninfected cells. -/
  θu : ℝ
  /-- The movement parameter $\theta_i$ of infected cells. -/
  θi : ℝ
  /-- The duplication rate is positive. -/
  duplication_pos : 0 < p
  /-- The infection rate is positive. -/
  infection_pos : 0 < β
  /-- The lysis rate is positive. -/
  lysis_pos : 0 < q
  /-- The carrying capacity is positive. -/
  capacity_pos : 0 < K
  /-- The movement parameter of uninfected cells is nonnegative. -/
  uninfected_motility_nonneg : 0 ≤ θu
  /-- The movement parameter of uninfected cells is at most one. -/
  uninfected_motility_le_one : θu ≤ 1
  /-- The movement parameter of infected cells is nonnegative. -/
  infected_motility_nonneg : 0 ≤ θi
  /-- The movement parameter of infected cells is at most one. -/
  infected_motility_le_one : θi ≤ 1

namespace Params

/-- **Logistic growth.** $G(\rho) = p(1 - \rho/K)$, which vanishes at the homeostatic pressure
$\bar P = K$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (1). -/
noncomputable def growth (m : Params) (ρ : ℝ) : ℝ := m.p * (1 - ρ / m.K)

/-- **Movement probability of the unbiased random walk.** A cell moves to either neighbour with
probability $\theta/2$, whatever the pressures are.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (2). -/
noncomputable def undirectedWeight (θ : ℝ) (_ρfrom _ρto : ℝ) : ℝ := θ / 2

/-- **Movement probability down the pressure gradient.** A cell moves from a site of pressure
$\rho$ to a neighbour of pressure $\rho'$ with probability $\theta(\rho - \rho')_+/(2\bar P)$,
with $\bar P = K$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (3). -/
noncomputable def pressureWeight (m : Params) (θ : ℝ) (ρfrom ρto : ℝ) : ℝ :=
  θ * max (ρfrom - ρto) 0 / (2 * m.K)

end Params

/-- **The density at a site after the movement step.** For a movement rule `w`, a density `c`
at the three sites and the pressure `ρ` at them, the cells that arrive from the two neighbours
plus those that stay:

$$F_{j-1\to j}\,c_{j-1} + F_{j+1\to j}\,c_{j+1}
+ (1 - F_{j\to j-1} - F_{j\to j+1})\,c_j.$$

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Appendix A, the mass-balance equation and Eq. (14). -/
noncomputable def moved (w : ℝ → ℝ → ℝ) (cl c cr ρl ρ ρr : ℝ) : ℝ :=
  w ρl ρ * cl + w ρr ρ * cr + (1 - w ρ ρl - w ρ ρr) * c

/-- **The density of uninfected cells at the next time step.** The cells present after the
movement step reproduce or die, with the factor $1 + \tau G(\rho_j^n)$, and then escape
infection, with the factor $1 - \tau\beta i_j^n/K$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Appendix A, the simplified mass-balance equation for $u_j^{n+1}$. -/
noncomputable def uNext (m : Params) (w : ℝ → ℝ → ℝ) (τ : ℝ)
    (ul u ur il i ir : ℝ) : ℝ :=
  moved w ul u ur (ul + il) (u + i) (ur + ir) *
    (1 + τ * m.growth (u + i)) * (1 - τ * m.β * i / m.K)

/-- **The density of infected cells at the next time step.** The infected cells present after
their movement step survive lysis, with the factor $1 - \tau q$, and the uninfected cells
present after their own movement step and their growth become infected with probability
$\tau\beta i_j^n/K$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Appendix A, the mass-balance equation for $i_j^{n+1}$. -/
noncomputable def iNext (m : Params) (wu wi : ℝ → ℝ → ℝ) (τ : ℝ)
    (ul u ur il i ir : ℝ) : ℝ :=
  moved wi il i ir (ul + il) (u + i) (ur + ir) * (1 - τ * m.q) +
    τ * m.β * i / m.K * (1 + τ * m.growth (u + i)) *
      moved wu ul u ur (ul + il) (u + i) (ur + ir)

/-- **The reaction terms of the uninfected cells.** $p u (1 - (u + i)/K) - \beta u i/K$, the
growth and infection terms common to both limiting systems.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eqs. (5) and (7). -/
noncomputable def uReaction (m : Params) (u i : ℝ) : ℝ :=
  m.p * u * (1 - (u + i) / m.K) - m.β * u * i / m.K

/-- **The reaction terms of the infected cells.** $\beta u i/K - q i$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eqs. (5) and (7). -/
noncomputable def iReaction (m : Params) (u i : ℝ) : ℝ :=
  m.β * u * i / m.K - m.q * i

/-- **The second derivative in space of a function of time and space.** -/
noncomputable def dxx (U : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := iteratedDeriv 2 (fun y => U t y) x

/-- **The right-hand side of the reaction-diffusion equation for uninfected cells.**
$D_u \partial_{xx} u + p u (1 - (u + i)/K) - \beta u i/K$ with $D_u = \theta_u D$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (5). -/
noncomputable def undirectedLimitU (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  m.θu * D * dxx U t x + uReaction m (U t x) (I t x)

/-- **The right-hand side of the reaction-diffusion equation for infected cells.**
$D_i \partial_{xx} i + \beta u i/K - q i$ with $D_i = \theta_i D$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (5). -/
noncomputable def undirectedLimitI (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  m.θi * D * dxx I t x + iReaction m (U t x) (I t x)

/-- **The right-hand side of the cross-diffusion equation for uninfected cells.**
$\frac{D_u}{K}\partial_x[u\,\partial_x(u + i)] + p u(1 - (u + i)/K) - \beta u i/K$ with
$D_u = \theta_u D$, the divergence written out as
$\frac{D_u}{K}(\partial_x u\,\partial_x \rho + u\,\partial_{xx}\rho)$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (7). -/
noncomputable def pressureLimitU (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  m.θu * D / m.K *
      (deriv (fun y => U t y) x * deriv (fun y => U t y + I t y) x +
        U t x * dxx (fun s y => U s y + I s y) t x) +
    uReaction m (U t x) (I t x)

/-- **The right-hand side of the cross-diffusion equation for infected cells.**
$\frac{D_i}{K}\partial_x[i\,\partial_x(u + i)] + \beta u i/K - q i$ with $D_i = \theta_i D$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (7). -/
noncomputable def pressureLimitI (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  m.θi * D / m.K *
      (deriv (fun y => I t y) x * deriv (fun y => U t y + I t y) x +
        I t x * dxx (fun s y => U s y + I s y) t x) +
    iReaction m (U t x) (I t x)

/-! ### Two space dimensions -/

/-- **The density at a site of the planar lattice after the movement step.** For a movement
rule `w`, the cells arriving from the four neighbours plus those that stay, where `c` and `ρ`
give the density and the pressure at the site and at its four neighbours, indexed by
$e \in \{(\pm1, 0), (0, \pm1)\}$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Remarks 1 and 2 (the four-neighbour walk). -/
noncomputable def moved2D (w : ℝ → ℝ → ℝ) (cn : Fin 4 → ℝ) (c : ℝ) (ρn : Fin 4 → ℝ) (ρ : ℝ) :
    ℝ :=
  ∑ e : Fin 4, w (ρn e) ρ * cn e + (1 - ∑ e : Fin 4, w ρ (ρn e)) * c

/-- **Movement probability of the unbiased walk in the plane.** A cell moves to each of its
four neighbours with probability $\theta/4$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Remark 1. -/
noncomputable def Params.undirectedWeight2D (θ : ℝ) (_ρfrom _ρto : ℝ) : ℝ := θ / 4

/-- **Movement probability down the pressure gradient in the plane.** A cell moves from a site
of pressure $\rho$ to a neighbour of pressure $\rho'$ with probability
$\theta(\rho - \rho')_+/(4\bar P)$, with $\bar P = K$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Remark 2. -/
noncomputable def Params.pressureWeight2D (m : Params) (θ : ℝ) (ρfrom ρto : ℝ) : ℝ :=
  θ * max (ρfrom - ρto) 0 / (4 * m.K)

/-- **The density of uninfected cells at the next time step, in the plane.**

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Appendix A with Remark 1. -/
noncomputable def uNext2D (m : Params) (w : ℝ → ℝ → ℝ) (τ : ℝ)
    (un : Fin 4 → ℝ) (u : ℝ) (inb : Fin 4 → ℝ) (i : ℝ) : ℝ :=
  moved2D w un u (fun e => un e + inb e) (u + i) *
    (1 + τ * m.growth (u + i)) * (1 - τ * m.β * i / m.K)

/-- **The density of infected cells at the next time step, in the plane.**

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Appendix A with Remark 2. -/
noncomputable def iNext2D (m : Params) (wu wi : ℝ → ℝ → ℝ) (τ : ℝ)
    (un : Fin 4 → ℝ) (u : ℝ) (inb : Fin 4 → ℝ) (i : ℝ) : ℝ :=
  moved2D wi inb i (fun e => un e + inb e) (u + i) * (1 - τ * m.q) +
    τ * m.β * i / m.K * (1 + τ * m.growth (u + i)) *
      moved2D wu un u (fun e => un e + inb e) (u + i)

/-- **The Laplacian in the plane of a function of time and two space variables.** -/
noncomputable def laplacian (U : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  iteratedDeriv 2 (fun z => U t z y) x + iteratedDeriv 2 (fun z => U t x z) y

/-- **The right-hand side of the planar reaction-diffusion equation for uninfected cells.**

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (5) with Remark 1. -/
noncomputable def undirectedLimitU2D (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    ℝ :=
  m.θu * D * laplacian U t x y + uReaction m (U t x y) (I t x y)

/-- **The right-hand side of the planar reaction-diffusion equation for infected cells.**

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (5) with Remark 1. -/
noncomputable def undirectedLimitI2D (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    ℝ :=
  m.θi * D * laplacian I t x y + iReaction m (U t x y) (I t x y)

/-- **The right-hand side of the planar cross-diffusion equation for uninfected cells.**
$\frac{D_u}{K}\nabla\cdot[u\,\nabla\rho] + p u(1 - \rho/K) - \beta u i/K$, the divergence
written out as $\frac{D_u}{K}(\nabla u \cdot \nabla\rho + u\,\Delta\rho)$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (7) with Remark 2. -/
noncomputable def pressureLimitU2D (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    ℝ :=
  m.θu * D / m.K *
      (deriv (fun z => U t z y) x * deriv (fun z => U t z y + I t z y) x +
        deriv (fun z => U t x z) y * deriv (fun z => U t x z + I t x z) y +
        U t x y * laplacian (fun s a b => U s a b + I s a b) t x y) +
    uReaction m (U t x y) (I t x y)

/-- **The right-hand side of the planar cross-diffusion equation for infected cells.**
$\frac{D_i}{K}\nabla\cdot[i\,\nabla\rho] + \beta u i/K - q i$.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for
spatial dynamics of infection by oncolytic viruses", *Bulletin of Mathematical Biology* 85
(2023), article 92, Eq. (7) with Remark 2. -/
noncomputable def pressureLimitI2D (m : Params) (D : ℝ) (U I : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    ℝ :=
  m.θi * D / m.K *
      (deriv (fun z => I t z y) x * deriv (fun z => U t z y + I t z y) x +
        deriv (fun z => I t x z) y * deriv (fun z => U t x z + I t x z) y +
        I t x y * laplacian (fun s a b => U s a b + I s a b) t x y) +
    iReaction m (U t x y) (I t x y)

/-- **The four neighbours of a point of the planar lattice,** at distance `δ` in the two
coordinate directions, in the order $(+\delta, 0)$, $(-\delta, 0)$, $(0, +\delta)$,
$(0, -\delta)$. -/
noncomputable def neighbours2D (V : ℝ → ℝ → ℝ → ℝ) (t x y δ : ℝ) : Fin 4 → ℝ :=
  ![V t (x + δ) y, V t (x - δ) y, V t x (y + δ), V t x (y - δ)]

end Domains.Biology.PopulationDynamics.OncolyticVirusContinuumLimit
