/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.DeficiencyZero.Integration
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace WantedExt.Biology.ProductFormStationaryWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The Anderson–Cotter product weight
`∏ s, c s ^ x s / ∏ j < x s / α s, θ s (x s - j * α s)` (Anderson–Cotter 2016, Eq. (10)), with
natural-number division in the bound `x s / α s` and an empty denominator product equal to one;
`α s = 0` gives an empty product, and a zero denominator gives zero. -/
noncomputable def productWeight {S : Type*} [Fintype S] (α : S → ℕ)
    (θ : S → ℕ → ℝ) (c : S → ℝ) (x : S → ℕ) : ℝ :=
  ∏ s, c s ^ x s / ∏ j ∈ Finset.range (x s / α s), θ s (x s - j * α s)

/-- A nonnegative stationary measure in the global-balance sense: a constant solution of the
master equation for jumps `N.fire r x` at rates `intensity r x`. Incoming reactions are indexed by
`N.prod r ≤ x`, with predecessor `N.unfire r x`; the state space is all of `S → ℕ`. -/
def IsStationaryMeasure {S ρ : Type*} [Fintype ρ] (N : ReactionNetwork S ρ)
    (intensity : ρ → (S → ℕ) → ℝ) (π : (S → ℕ) → ℝ) : Prop := by
  classical
  exact (∀ x, 0 ≤ π x) ∧ ∀ x,
    π x * ∑ r, intensity r x =
      ∑ r ∈ Finset.univ.filter (fun r => N.prod r ≤ x),
        π (N.unfire r x) * intensity r (N.unfire r x)

/-- **Product-form stationary measures for non-mass-action kinetics** (Anderson–Cotter).
For finitely many species and reactions, let `α s` be the gcd of the reactant coefficients
when it exceeds one, and one otherwise (including gcd zero for a species never consumed).
Suppose `θ s z` vanishes for `z < α s` and is positive for `α s ≤ z`, and the intensities are
`κ r * ∏ s, ∏ j < src r s / α s, θ s (x s - j * α s)`. Natural subtraction extends the
formula to unavailable reactants: negative arguments become zero, where `θ` vanishes.
If the same positive rate constants `κ` admit a positive complex-balanced concentration `c`
for the deterministic mass-action system, then `productWeight α θ c` is a stationary measure
on all molecule-count states. Whenever these weights are summable, their total `Z` is positive,
and division by `Z` gives a stationary probability distribution, expressed by nonnegativity,
global balance and `HasSum` one. Stationarity here is the source's master-equation formulation.

The case `α s = 1` is the Anderson–Craciun–Kurtz form; taking `θ s z = z` gives mass action.
For weakly reversible deficiency-zero networks, the complex-balance hypothesis is supplied by
`ReactionNetwork.exists_pos_isComplexBalanced`.

Sources: D. F. Anderson and S. L. Cotter, "Product-form stationary distributions for deficiency
zero networks with non-mass action kinetics", Bull. Math. Biol. 78 (2016), Assumption 1,
Eq. (8), Theorem 2 and its proof, DOI: 10.1007/s11538-016-0220-y; D. F. Anderson,
G. Craciun and T. G. Kurtz, "Product-form stationary distributions for deficiency zero chemical
reaction networks", Bull. Math. Biol. 72 (2010), DOI: 10.1007/s11538-010-9517-4. -/
theorem_wanted productWeight_stationary_of_isComplexBalanced {S ρ : Type*}
    [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (α : S → ℕ)
    (hα : ∀ s, α s = max 1 (Finset.univ.gcd fun r => N.src r s))
    (θ : S → ℕ → ℝ) (hθzero : ∀ s z, z < α s → θ s z = 0)
    (hθpos : ∀ s z, α s ≤ z → 0 < θ s z)
    (κ : ρ → ℝ) (hκ : ∀ r, 0 < κ r) (intensity : ρ → (S → ℕ) → ℝ)
    (hIntensity : ∀ r x, intensity r x = κ r *
      ∏ s, ∏ j ∈ Finset.range (N.src r s / α s), θ s (x s - j * α s))
    (c : S → ℝ) (hc : ∀ s, 0 < c s) (hcb : N.IsComplexBalanced κ c) :
    IsStationaryMeasure N intensity (productWeight α θ c) ∧
      (Summable (productWeight α θ c) →
        let Z := ∑' x, productWeight α θ c x
        0 < Z ∧ IsStationaryMeasure N intensity (fun x => productWeight α θ c x / Z) ∧
          HasSum (fun x => productWeight α θ c x / Z) 1)

end WantedExt.Biology.ProductFormStationaryWanted
