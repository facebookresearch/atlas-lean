/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-! # Flux-fraction formulation of growth balance analysis -/

@[expose] public section

namespace WantedExt.Biology.FluxFractionGrowthBalanceWanted

open Matrix
open scoped BigOperators

/-- **Column sums of a real matrix.** For a matrix `M` whose row index is finite,
$\mathrm{columnSums}(M)_j=\sum_i M_{ij}$ is the sum of column `j` (for a mass fraction matrix, the
net mass gained by reaction `j`). -/
noncomputable def columnSums {I J : Type*} [Fintype I] (M : Matrix I J ℝ) : J → ℝ :=
  fun j => ∑ i, M i j

/-- **Biomass fractions.** For concentrations $c$ and total density $\rho$,
$\mathrm{biomassFractions}(\rho,c)_i=c_i/\rho$: the concentration of reactant `i` divided by the
total density `ρ` (real division, so $0$ when $\rho=0$). -/
noncomputable def biomassFractions {I : Type*} (ρ : ℝ) (c : I → ℝ) : I → ℝ :=
  fun i => c i / ρ

/-- **Flux fractions.** For fluxes $v$, growth rate $\mu$ and density $\rho$,
$\mathrm{fluxFractions}(\mu,\rho,v)_j=v_j/(\mu\rho)$: each flux divided by the net growth $\mu\rho$
(real division, so $0$ when $\mu\rho=0$). -/
noncomputable def fluxFractions {J : Type*} (μ ρ : ℝ) (v : J → ℝ) : J → ℝ :=
  fun j => v j / (μ * ρ)

/-- **Turnover times as functions of flux fractions.** For a mass fraction matrix $M$, a
turnover-time function $\tau$ and density $\rho$,
$\mathrm{fractionTurnover}(M,\tau,\rho,x,f)=\tau(\rho\,(Mf),x)$: the turnover times at the
concentrations $\rho\,(Mf)$ reconstructed from the flux fractions `f`, in the environment `x`. -/
noncomputable def fractionTurnover {I J X : Type*} [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (ρ : ℝ) (x : X)
    (f : J → ℝ) : J → ℝ :=
  τ (ρ • (M *ᵥ f)) x

/-- **Balanced growth state of a density-constrained model.** For a mass fraction matrix $M$, a
turnover-time function $\tau$ with domain $D$, the protein row $a$, density $\rho$ and environment
$x$, $(c,p,v)$ is a balanced growth state at growth rate `μ` when $D(c,x)$ (turnover times defined
at `c`), $0<\mu$, $Mv=\mu c$ (mass conservation), $p=v\odot\tau(c,x)$ (reaction kinetics),
$c_a=\sum_j p_j$ (total protein in row `a`), $\rho=\sum_i c_i$ (constant density), $0\le c$ and
$0\le p$. Vector products and inequalities are entrywise. -/
def IsBalancedGrowthState {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (a : I) (ρ : ℝ) (x : X) (μ : ℝ) (c : I → ℝ) (p v : J → ℝ) : Prop :=
  D c x ∧ 0 < μ ∧ M *ᵥ v = μ • c ∧ p = v * τ c x ∧
    c a = ∑ j, p j ∧ ρ = ∑ i, c i ∧ 0 ≤ c ∧ 0 ≤ p

/-- **Feasible flux fractions.** For a mass fraction matrix $M$, a turnover-time function $\tau$
with domain $D$, density $\rho$ and environment $x$: the flux fractions `f` with $D(\rho\,(Mf),x)$
(turnover times defined), $\mathrm{columnSums}(M)\cdot f=1$,
$0\le f\odot\mathrm{fractionTurnover}(M,\tau,\rho,x,f)$ and $0\le Mf$; products and inequalities are
entrywise. -/
def feasibleFluxFractions {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (ρ : ℝ) (x : X) : Set (J → ℝ) :=
  {f | D (ρ • (M *ᵥ f)) x ∧ columnSums M ⬝ᵥ f = 1 ∧
    0 ≤ f * fractionTurnover M τ ρ x f ∧ 0 ≤ M *ᵥ f}

/-- **Growth function of flux fractions.** For a mass fraction matrix $M$, a turnover-time function
$\tau$, the protein row $a$, the ribosome $r$, density $\rho$, environment $x$ and flux fractions
$f$, $\mathrm{growthFunction}(M,\tau,a,r,\rho,x,f)$ is
$M_{ar}f_r/(f\cdot\mathrm{fractionTurnover}(M,\tau,\rho,x,f))$; real division gives $0$ where the
denominator vanishes. -/
noncomputable def growthFunction {I J X : Type*} [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (a : I) (r : J)
    (ρ : ℝ) (x : X) (f : J → ℝ) : ℝ :=
  M a r * f r / (f ⬝ᵥ fractionTurnover M τ ρ x f)

/-- The flux-fraction formulation of growth balance analysis for a finite network at fixed
environment `x` and positive density `ρ`. It specifies density-constrained balanced states,
the biomass fractions `b = c / ρ`, the flux fractions `f = v / (μ * ρ)`, turnover times
`τ(f) = τ(ρ • (M *ᵥ f), x)`, and the growth quotient
`μ(f) = M a r * f r / (f ⬝ᵥ τ(f))` on its domain. The optimization problem maximizes this
quotient subject to `columnSums M ⬝ᵥ f = 1`, `f * τ(f) ≥ 0`, and `M *ᵥ f ≥ 0`.

The reactants other than `a` are metabolites. Reactions are transports in `transport`,
the single ribosome `r ∉ transport`, and enzymes outside both. Only the ribosome produces
protein: `M a j = 0` for `j ≠ r` and `0 < M a r`. The column sums `columnSums M j` are `0`
for `r` and for every enzyme and nonzero for every transport (the source's Eq. (2)).
`D` is the common domain of the turnover
times, which are nonzero there. Finite index types encode the finite reaction network;
`a` and `r` ensure nonempty index types. Fraction maps use totalized real division outside
positive balanced states. The growth function is specified only where turnover times are
defined and its denominator is nonzero. The maximizer predicate includes feasibility and
membership in this domain; no existence or uniqueness of a maximizer is asserted.

Source: H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher,
"Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth",
PLoS Computational Biology 19 (2023), e1011156, https://doi.org/10.1371/journal.pcbi.1011156,
Results, "Growth modeling", Eqs. (2)–(8), and "A reformulation in terms of flux fractions f",
Eqs. (9)–(21). -/
public def_wanted fluxFractionFormulationOfGrowthBalanceAnalysis
    {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (a : I) (r : J) (transport : Set J) (ρ : ℝ) (x : X)
    (hρ : 0 < ρ) (hprotein : ∀ j, j ≠ r → M a j = 0) (hribosome : 0 < M a r)
    (hr_not_transport : r ∉ transport) (hγr : columnSums M r = 0)
    (hγe : ∀ j, j ≠ r → j ∉ transport → columnSums M j = 0)
    (hγs : ∀ j ∈ transport, columnSums M j ≠ 0)
    (hτ : ∀ c, D c x → ∀ j, τ c x j ≠ 0) :
    Σ state : ℝ → (I → ℝ) → (J → ℝ) → (J → ℝ) → Prop,
    Σ biomass : (I → ℝ) → I → ℝ,
    Σ flux : ℝ → (J → ℝ) → J → ℝ,
    Σ turnover : (J → ℝ) → J → ℝ,
    Σ growthDomain : Set (J → ℝ),
    Σ growth : (J → ℝ) → ℝ,
    Σ feasible : Set (J → ℝ),
    {maximizer : (J → ℝ) → Prop //
      state = IsBalancedGrowthState M τ D a ρ x ∧
      biomass = biomassFractions ρ ∧
      flux = (fun μ v => fluxFractions μ ρ v) ∧
      turnover = fractionTurnover M τ ρ x ∧
      growthDomain = {f | D (ρ • (M *ᵥ f)) x ∧ f ⬝ᵥ turnover f ≠ 0} ∧
      (∀ f, f ∈ growthDomain → growth f = growthFunction M τ a r ρ x f) ∧
      feasible = feasibleFluxFractions M τ D ρ x ∧
      (∀ f, maximizer f ↔ f ∈ feasible ∩ growthDomain ∧
        IsMaxOn growth (feasible ∩ growthDomain) f)}

end WantedExt.Biology.FluxFractionGrowthBalanceWanted
