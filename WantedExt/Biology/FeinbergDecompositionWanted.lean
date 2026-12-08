/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.SupIndep

@[expose] public section

namespace WantedExt.Biology.FeinbergDecompositionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped NNReal

/-- The common concentration space in which every species has positive concentration. -/
def PositiveConcentration (S : Type*) := {x : S → ℝ // ∀ s, 0 < x s}

/-- The reactions assigned to block `i`, retaining the full network's species. -/
def subnetwork {S ρ ι : Type*} (N : ReactionNetwork S ρ) (block : ρ → ι) (i : ι) :
    ReactionNetwork S {r // block r = i} where
  src r := N.src r.1
  prod r := N.prod r.1

/-- The species-formation field for arbitrary nonnegative reaction rates on positive states:
`f(x) = ∑ r, K r x • (prod r - src r)`, the reaction vectors (product complex minus source
complex) weighted by the rates `K r x`. -/
noncomputable def formationRate {S ρ : Type*} [Fintype ρ] (N : ReactionNetwork S ρ)
    (K : ρ → PositiveConcentration S → ℝ≥0) (x : PositiveConcentration S) : S → ℝ :=
  fun s => ∑ r, (K r x : ℝ) * ((N.prod r s : ℝ) - N.src r s)

/-- Positive steady states are the zeros of the species-formation field. -/
def positiveSteadyStates {S ρ : Type*} [Fintype ρ] (N : ReactionNetwork S ρ)
    (K : ρ → PositiveConcentration S → ℝ≥0) : Set (PositiveConcentration S) :=
  {x | formationRate N K x = 0}

open Classical in
/-- **Feinberg's decomposition theorem.** For a finite chemical reaction network with arbitrary
nonnegative kinetics, every reaction partition satisfies `⋂ i, Eᵢ ⊆ E`. If the subnetwork
stoichiometric subspaces are independent, then `⋂ i, Eᵢ = E`.

The assignment `block` encodes disjoint, exhaustive reaction blocks; empty blocks are allowed.
Each subnetwork uses the restriction of the same kinetics `K` and the same positive concentration
space. Independence is `iSupIndep` of the subnetwork stoichiometric subspaces: their sum is
automatically the full stoichiometric subspace because the blocks partition the reactions.
Complexes have natural-number stoichiometric coefficients.

Source: B. S. Hernandez, P. V. N. Lubenia, M. D. Johnston and J. K. Kim,
"A framework for deriving analytic steady states of biochemical reaction networks",
PLOS Computational Biology 19(4) (2023), e1011039, section "Network decomposition", Theorem 1,
https://doi.org/10.1371/journal.pcbi.1011039, attributed there to M. Feinberg. -/
theorem_wanted positiveSteadyStates_decomposition {S ρ ι : Type*}
    [Fintype S] [Fintype ρ] [Fintype ι] (N : ReactionNetwork S ρ)
    (K : ρ → PositiveConcentration S → ℝ≥0) (block : ρ → ι) :
    ((⋂ i, positiveSteadyStates (subnetwork N block i) (fun r => K r.1)) ⊆
      positiveSteadyStates N K) ∧
    (iSupIndep (fun i => (subnetwork N block i).stoichiometricSubspace) →
      (⋂ i, positiveSteadyStates (subnetwork N block i) (fun r => K r.1)) =
        positiveSteadyStates N K)

end WantedExt.Biology.FeinbergDecompositionWanted
