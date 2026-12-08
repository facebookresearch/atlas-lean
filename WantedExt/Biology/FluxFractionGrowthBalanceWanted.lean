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

/-- Net mass gained by each reaction. -/
noncomputable def columnSums {I J : Type*} [Fintype I] (M : Matrix I J ℝ) : J → ℝ :=
  fun j => ∑ i, M i j

/-- Reactant mass fractions at total density `ρ`. -/
noncomputable def biomassFractions {I : Type*} (ρ : ℝ) (c : I → ℝ) : I → ℝ :=
  fun i => c i / ρ

/-- Fluxes normalized by the net growth `μ * ρ`. -/
noncomputable def fluxFractions {J : Type*} (μ ρ : ℝ) (v : J → ℝ) : J → ℝ :=
  fun j => v j / (μ * ρ)

/-- Turnover times evaluated at concentrations reconstructed from flux fractions. -/
noncomputable def fractionTurnover {I J X : Type*} [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (ρ : ℝ) (x : X)
    (f : J → ℝ) : J → ℝ :=
  τ (ρ • (M *ᵥ f)) x

/-- Density-constrained balanced growth on the common turnover-time domain `D`.
Vector products and inequalities are entrywise. -/
def IsBalancedGrowthState {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (a : I) (ρ : ℝ) (x : X) (μ : ℝ) (c : I → ℝ) (p v : J → ℝ) : Prop :=
  D c x ∧ 0 < μ ∧ M *ᵥ v = μ • c ∧ p = v * τ c x ∧
    c a = ∑ j, p j ∧ ρ = ∑ i, c i ∧ 0 ≤ c ∧ 0 ≤ p

/-- The three flux-fraction constraints, wherever turnover times are defined. -/
def feasibleFluxFractions {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (ρ : ℝ) (x : X) : Set (J → ℝ) :=
  {f | D (ρ • (M *ᵥ f)) x ∧ columnSums M ⬝ᵥ f = 1 ∧
    0 ≤ f * fractionTurnover M τ ρ x f ∧ 0 ≤ M *ᵥ f}

/-- The growth quotient, with real division totalized outside its nonzero-denominator domain. -/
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
the single ribosome `r`, and enzymes outside both. `D` is the common domain of the turnover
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
