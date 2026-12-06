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

@[expose] public section

namespace WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted

/-- Feasibility for supplied chemical potentials: every active internal reaction has strictly
negative flux times Gibbs energy. The exchange reactions are the complement of `I`. -/
def IsThermodynamicallyFeasibleFor {M R : Type*} [Fintype M]
    (S : Matrix M R ℝ) (I : Set R) (μ : M → ℝ) (v : R → ℝ) : Prop :=
  ∀ r ∈ I, v r ≠ 0 → v r * (S.transpose.mulVec μ) r < 0

/-- Thermodynamic feasibility means feasibility for some chemical-potential vector. -/
def IsThermodynamicallyFeasible {M R : Type*} [Fintype M]
    (S : Matrix M R ℝ) (I : Set R) (v : R → ℝ) : Prop :=
  ∃ μ : M → ℝ, IsThermodynamicallyFeasibleFor S I μ v

/-- **Thermodynamically feasible flux for given chemical potentials.** For finite species `M`
and reactions `R`, the internal reactions are `I` and the exchange reactions are its complement.
The Gibbs energy is `S.transpose.mulVec μ`, whose coordinates are `∑ m, S m r * μ m`.
An internal reaction with nonzero flux must have strictly negative flux times Gibbs energy;
equivalently, negative energy permits nonnegative flux, positive energy permits nonpositive
flux, and zero energy forces zero flux. Inactive and exchange reactions impose no constraint.
Unqualified feasibility means that some supplied potential vector meets this condition.
Feasibility is invariant under positive scaling of flux and under `μ ↦ λ • μ + η`, with
`λ > 0` and `η` annihilating every internal stoichiometric column.

Potentials have units of energy per amount, stoichiometry has products positive, and flux is
signed relative to the written reaction direction. Ideal dilute potentials may use
`μₘ = μₘ° + RT log(cₘ / c°)` with positive concentrations and concentration standard.
Charged transport uses electrochemical potentials including the compartment's `zₘ F ψ` term.
Transformed potentials use each compartment's specified pH consistently, including proton
transport and reservoirs. These are conventions for supplying `μ`, rather than extra flux
constraints.

Sources: D. De Martino et al., "Counting and correcting thermodynamically infeasible flux
cycles in genome-scale metabolic networks", Metabolites 3 (2013), 946–966, Section 1,
Equations (1) and (2) and the definition of Ω preceding (2), doi:10.3390/metabo3040946;
A. Kümmel, S. Panke and M. Heinemann, "Systematic assignment of thermodynamic constraints in
metabolic network models", BMC Bioinformatics 7 (2006), 512, Results, Equation (1),
doi:10.1186/1471-2105-7-512. -/
theorem_wanted thermodynamicallyFeasibleFlux_spec {M R : Type*} [Fintype M] [Fintype R]
    (S : Matrix M R ℝ) (I : Set R) (μ : M → ℝ) (v : R → ℝ) :
    (∀ r : R, (S.transpose.mulVec μ) r = ∑ m : M, S m r * μ m) ∧
    (IsThermodynamicallyFeasibleFor S I μ v ↔
      ∀ r ∈ I,
        ((S.transpose.mulVec μ) r < 0 → 0 ≤ v r) ∧
        (0 < (S.transpose.mulVec μ) r → v r ≤ 0) ∧
        ((S.transpose.mulVec μ) r = 0 → v r = 0)) ∧
    (IsThermodynamicallyFeasible S I v ↔
      ∃ ν : M → ℝ, ∀ r ∈ I, v r ≠ 0 → v r * (∑ m : M, S m r * ν m) < 0) ∧
    (∀ (c : ℝ) (η : M → ℝ), 0 < c →
      (∀ r ∈ I, ∑ m : M, S m r * η m = 0) →
      (IsThermodynamicallyFeasibleFor S I (c • μ + η) v ↔
        IsThermodynamicallyFeasibleFor S I μ v)) ∧
    (∀ c : ℝ, 0 < c →
      (IsThermodynamicallyFeasibleFor S I μ (c • v) ↔
        IsThermodynamicallyFeasibleFor S I μ v))

end WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted
