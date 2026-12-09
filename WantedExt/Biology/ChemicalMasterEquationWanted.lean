/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

namespace WantedExt.Biology.ChemicalMasterEquationWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped BigOperators

/-- Extend a real-valued function on molecule counts by zero outside the nonnegative
integer lattice. -/
noncomputable def zeroExtend {S : Type*} (f : (S → ℕ) → ℝ) : (S → ℤ) → ℝ :=
  Set.indicator {y | ∀ s, 0 ≤ y s} (fun y => f (fun s => (y s).toNat))

/-- The chemical master equation for a finite, well-mixed reaction network with arbitrary
nonnegative propensities, which vanish when any reactant is unavailable. The wanted predicate
holds exactly for functions taking values in `[0, 1]` at nonnegative times, agreeing with the
initial probability distribution, and satisfying the Kolmogorov forward equation at each
molecule-count state. The integer displacement is `ζ r s = prod r s - src r s`; both
propensities and probabilities are extended by zero outside the nonnegative lattice.
Derivatives are taken within `t ≥ 0`, giving the right derivative at `0`.

Sources: D. T. Gillespie, "A rigorous derivation of the chemical master equation",
Physica A 188 (1992), 404–425, Section 4, Eq. (24),
https://doi.org/10.1016/0378-4371(92)90283-v;
D. F. Anderson and T. G. Kurtz, *Stochastic Analysis of Biochemical Systems* (2015),
Chapter 1, Section 1.2, Eq. (1.9), https://doi.org/10.1007/978-3-319-16895-1;
N. G. van Kampen, *Stochastic Processes in Physics and Chemistry*, 3rd ed. (2007),
Chapter V, https://doi.org/10.1016/B978-0-444-52965-7.X5000-4. -/
public def_wanted chemical_master_equation
    {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (a : ρ → (S → ℕ) → ℝ)
    (ha_nonneg : ∀ r x, 0 ≤ a r x)
    (ha_disabled : ∀ r x, (∃ s, x s < N.src r s) → a r x = 0)
    (μ₀ : (S → ℕ) → ℝ)
    (hμ₀_nonneg : ∀ x, 0 ≤ μ₀ x) (hμ₀_sum : HasSum μ₀ 1) :
    { IsSolution : ((S → ℕ) → ℝ → ℝ) → Prop //
      ∀ P, IsSolution P ↔
        (∀ x t, 0 ≤ t → P x t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x, P x 0 = μ₀ x) ∧
        (∀ x t, 0 ≤ t →
          HasDerivWithinAt (fun u => P x u)
            (∑ r, let ζ : S → ℤ := fun s => (N.prod r s : ℤ) - (N.src r s : ℤ)
                  let y : S → ℤ := fun s => (x s : ℤ) - ζ s
                  zeroExtend (a r) y * zeroExtend (fun z => P z t) y - a r x * P x t)
            (Set.Ici 0) t) }

end WantedExt.Biology.ChemicalMasterEquationWanted
