/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.SupIndep

import Mathlib.LinearAlgebra.DFinsupp

/-!
# Feinberg's decomposition theorem for positive steady states

`WantedExt.Biology.FeinbergDecompositionWanted.PositiveConcentration` and
`WantedExt.Biology.FeinbergDecompositionWanted.positiveSteadyStates` describe positive states
and equilibria for arbitrary nonnegative kinetics.
`WantedExt.Biology.FeinbergDecompositionWanted.subnetwork` restricts reactions to a partition
block, and `WantedExt.Biology.FeinbergDecompositionWanted.formationRate` is its formation field.

The private lemmas
`WantedExt.Biology.FeinbergDecompositionWanted.formationRate_mem` and
`WantedExt.Biology.FeinbergDecompositionWanted.formationRate_sum` establish subspace membership
and the partition identity for formation fields.

## Main results

* `WantedExt.Biology.FeinbergDecompositionWanted.positiveSteadyStates_decomposition` proves
  inclusion of common block equilibria in the full steady-state set, and equality when the
  block stoichiometric subspaces are independent. Empty blocks are allowed.

## References

* B. S. Hernandez, P. V. N. Lubenia, M. D. Johnston and J. K. Kim,
  "A framework for deriving analytic steady states of biochemical reaction networks",
  PLOS Computational Biology 19(4) (2023), e1011039, section "Network decomposition", Theorem 1,
  https://doi.org/10.1371/journal.pcbi.1011039, attributed there to M. Feinberg.
-/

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

private theorem formationRate_mem {S ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) (K : ρ → PositiveConcentration S → ℝ≥0)
    (x : PositiveConcentration S) : formationRate N K x ∈ N.stoichiometricSubspace := by
  have h : (∑ r, (K r x : ℝ) • (fun s => (N.prod r s : ℝ) - N.src r s)) ∈
      N.stoichiometricSubspace := by
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨r, rfl⟩)
  have heq : formationRate N K x =
      ∑ r, (K r x : ℝ) • (fun s => (N.prod r s : ℝ) - N.src r s) := by
    ext s
    simp [formationRate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact h

open scoped Classical in
private theorem formationRate_sum {S ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (N : ReactionNetwork S ρ) (K : ρ → PositiveConcentration S → ℝ≥0)
    (block : ρ → ι) (x : PositiveConcentration S) :
    (∑ i, formationRate (subnetwork N block i) (fun r => K r.1) x) =
      formationRate N K x := by
  ext s
  simp only [Finset.sum_apply, formationRate, subnetwork]
  simp_rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter
    (fun r => (K r x : ℝ) * ((N.prod r s : ℝ) - N.src r s))]
  exact Finset.sum_fiberwise Finset.univ block _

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
public theorem positiveSteadyStates_decomposition {S ρ ι : Type*}
    [Fintype S] [Fintype ρ] [Fintype ι] (N : ReactionNetwork S ρ)
    (K : ρ → PositiveConcentration S → ℝ≥0) (block : ρ → ι) :
    ((⋂ i, positiveSteadyStates (subnetwork N block i) (fun r => K r.1)) ⊆
      positiveSteadyStates N K) ∧
    (iSupIndep (fun i => (subnetwork N block i).stoichiometricSubspace) →
      (⋂ i, positiveSteadyStates (subnetwork N block i) (fun r => K r.1)) =
        positiveSteadyStates N K) := by
  have inclusion : (⋂ i, positiveSteadyStates (subnetwork N block i) (fun r => K r.1)) ⊆
      positiveSteadyStates N K := by
    intro x hx
    have hzero : ∀ i, formationRate (subnetwork N block i) (fun r => K r.1) x = 0 :=
      fun i => Set.mem_iInter.mp hx i
    change formationRate N K x = 0
    rw [← formationRate_sum N K block x]
    simp [hzero]
  refine ⟨inclusion, fun hind => Set.Subset.antisymm inclusion ?_⟩
  intro x hx
  apply Set.mem_iInter.mpr
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind
    Finset.univ (fun i => formationRate (subnetwork N block i) (fun r => K r.1) x)
    (fun i _ => formationRate_mem _ _ x)
    ((formationRate_sum N K block x).trans hx)
  exact fun i => hzero i (Finset.mem_univ i)

end WantedExt.Biology.FeinbergDecompositionWanted
