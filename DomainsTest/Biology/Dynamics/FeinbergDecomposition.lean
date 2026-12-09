/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FeinbergDecomposition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum

/-!
# Tests for Feinberg's decomposition theorem

The examples apply
`WantedExt.Biology.FeinbergDecompositionWanted.positiveSteadyStates_decomposition` to two
nonzero coordinate-axis blocks and to two dependent blocks. The independent network has a
positive equilibrium and a positive state that is not steady. The dependent network has a
common block equilibrium, an extra full-network equilibrium caused by cancellation, and a
positive state that is not steady.

The finite index is `DomainsTest.Biology.FeinbergDecomposition.Pair`, with instance
`DomainsTest.Biology.FeinbergDecomposition.pairFintype` and summation lemma
`DomainsTest.Biology.FeinbergDecomposition.sum_pair`. The singleton-block calculations use
`DomainsTest.Biology.FeinbergDecomposition.id_block_field` and
`DomainsTest.Biology.FeinbergDecomposition.id_block_subspace`.

The independent example uses `DomainsTest.Biology.FeinbergDecomposition.axisNetwork`,
`DomainsTest.Biology.FeinbergDecomposition.axisRates`,
`DomainsTest.Biology.FeinbergDecomposition.axisEquilibrium`, and
`DomainsTest.Biology.FeinbergDecomposition.axisOther`, with independence established by
`DomainsTest.Biology.FeinbergDecomposition.axis_independent`.
The cancellation example uses `DomainsTest.Biology.FeinbergDecomposition.dependentNetwork`,
`DomainsTest.Biology.FeinbergDecomposition.dependentRates`,
`DomainsTest.Biology.FeinbergDecomposition.one`, `DomainsTest.Biology.FeinbergDecomposition.two`,
and `DomainsTest.Biology.FeinbergDecomposition.three`.

## Main results

* `DomainsTest.Biology.FeinbergDecomposition.axis_decomposition` tests equality under
  independence.
* `DomainsTest.Biology.FeinbergDecomposition.axis_equilibrium_steady` and
  `DomainsTest.Biology.FeinbergDecomposition.one_steady` test inclusion from common equilibria.
* `DomainsTest.Biology.FeinbergDecomposition.axis_other_not_steady` and
  `DomainsTest.Biology.FeinbergDecomposition.three_not_steady` give nonsteady positive states.
* `DomainsTest.Biology.FeinbergDecomposition.two_steady` and
  `DomainsTest.Biology.FeinbergDecomposition.two_not_common` exhibit cancellation.
* `DomainsTest.Biology.FeinbergDecomposition.dependent_not_independent` tests that independence
  fails for the cancellation example.
-/

namespace DomainsTest.Biology.FeinbergDecomposition

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.FeinbergDecompositionWanted
open scoped NNReal

private inductive Pair
  | first
  | second

open Pair

open Classical in
private noncomputable instance pairFintype : Fintype Pair :=
  ⟨{first, second}, by intro r; cases r <;> simp⟩

open Classical in
private theorem sum_pair {M : Type*} [AddCommMonoid M] (f : Pair → M) :
    ∑ r, f r = f first + f second := by
  change (∑ r ∈ {first, second}, f r) = _
  simp

open Classical in
private theorem id_block_field {S ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) (K : ρ → PositiveConcentration S → ℝ≥0)
    (i : ρ) (x : PositiveConcentration S) :
    formationRate (subnetwork N id i) (fun r => K r.1) x =
      (K i x : ℝ) • (fun s => (N.prod i s : ℝ) - N.src i s) := by
  ext s
  simp only [formationRate, subnetwork, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter
    (fun r => (K r x : ℝ) * ((N.prod r s : ℝ) - N.src r s))]
  simp [Finset.sum_filter]

private theorem id_block_subspace {S ρ : Type*} (N : ReactionNetwork S ρ) (i : ρ) :
    (subnetwork N id i).stoichiometricSubspace =
      ℝ ∙ (fun s => (N.prod i s : ℝ) - N.src i s) := by
  have hrange : Set.range (fun r : {r // id r = i} =>
      fun s => (N.prod r.1 s : ℝ) - N.src r.1 s) =
      {fun s => (N.prod i s : ℝ) - N.src i s} := by
    ext v
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      change r = i at hr
      subst r
      exact Set.mem_singleton _
    · intro hv
      exact ⟨⟨i, rfl⟩, (Set.mem_singleton_iff.mp hv).symm⟩
  change Submodule.span ℝ (Set.range (fun r : {r // id r = i} =>
    fun s => (N.prod r.1 s : ℝ) - N.src r.1 s)) = _
  rw [hrange]

open Classical in
private noncomputable def axisNetwork : ReactionNetwork Pair Pair where
  src _ _ := 0
  prod r s := if r = s then 1 else 0

open Classical in
private noncomputable def axisRates (r : Pair) (x : PositiveConcentration Pair) : ℝ≥0 :=
  NNReal.mk ((x.1 r - if r = second then 2 else 1) ^ 2) (sq_nonneg _)

open Classical in
private noncomputable def axisEquilibrium : PositiveConcentration Pair :=
  ⟨fun s => if s = second then 2 else 1, by intro s; cases s <;> norm_num⟩

private def axisOther : PositiveConcentration Pair :=
  ⟨fun _ => 3, by intro s; norm_num⟩

private theorem axis_independent :
    iSupIndep (fun i => (subnetwork axisNetwork id i).stoichiometricSubspace) := by
  classical
  have hspace (i : Pair) : (subnetwork axisNetwork id i).stoichiometricSubspace =
      ℝ ∙ Pi.single i 1 := by
    rw [id_block_subspace]
    have hv : (fun s => (axisNetwork.prod i s : ℝ) - axisNetwork.src i s) =
        Pi.single i 1 := by
      funext s
      cases i <;> cases s <;> simp [axisNetwork]
    rw [hv]
  simpa only [hspace] using
    (Pi.linearIndependent_single_one Pair ℝ).iSupIndep_span_singleton

open Classical in
private theorem axis_decomposition : (⋂ i, positiveSteadyStates (subnetwork axisNetwork id i)
    (fun r => axisRates r.1)) = positiveSteadyStates axisNetwork axisRates := by
  exact
    (positiveSteadyStates_decomposition axisNetwork axisRates id).2 axis_independent

open Classical in
private theorem axis_equilibrium_steady :
    axisEquilibrium ∈ positiveSteadyStates axisNetwork axisRates := by
  apply (positiveSteadyStates_decomposition axisNetwork axisRates id).1
  apply Set.mem_iInter.mpr
  intro i
  change formationRate _ _ _ = 0
  rw [id_block_field]
  cases i <;> simp [axisRates, axisEquilibrium]

private theorem axis_other_not_steady :
    axisOther ∉ positiveSteadyStates axisNetwork axisRates := by
  intro h
  have hfirst := congrFun h first
  simp only [formationRate, sum_pair] at hfirst
  norm_num [axisRates, axisNetwork, axisOther] at hfirst

open Classical in
private noncomputable def dependentNetwork : ReactionNetwork Unit Pair where
  src r _ := if r = second then 1 else 0
  prod r _ := if r = second then 0 else 1

open Classical in
private noncomputable def dependentRates (r : Pair) (x : PositiveConcentration Unit) : ℝ≥0 :=
  NNReal.mk (if r = second then (x.1 () - 1) ^ 2 * (x.1 () / 2) else (x.1 () - 1) ^ 2) (by
    split
    · exact mul_nonneg (sq_nonneg _) (div_nonneg (le_of_lt (x.2 ())) (by norm_num))
    · exact sq_nonneg _)

private def one : PositiveConcentration Unit := ⟨fun _ => 1, by intro s; norm_num⟩

private def two : PositiveConcentration Unit := ⟨fun _ => 2, by intro s; norm_num⟩

private def three : PositiveConcentration Unit := ⟨fun _ => 3, by intro s; norm_num⟩

open Classical in
private theorem one_steady : one ∈ positiveSteadyStates dependentNetwork dependentRates := by
  apply (positiveSteadyStates_decomposition dependentNetwork dependentRates id).1
  apply Set.mem_iInter.mpr
  intro i
  change formationRate _ _ _ = 0
  rw [id_block_field]
  cases i <;> simp [dependentRates, one]

private theorem two_steady : two ∈ positiveSteadyStates dependentNetwork dependentRates := by
  change formationRate _ _ _ = 0
  ext s
  simp only [formationRate, sum_pair]
  norm_num [dependentNetwork, dependentRates, two]

open Classical in
private theorem two_not_common :
    two ∉ ⋂ i, positiveSteadyStates (subnetwork dependentNetwork id i)
      (fun r => dependentRates r.1) := by
  intro h
  have hf := Set.mem_iInter.mp h first
  change formationRate _ _ _ = 0 at hf
  rw [id_block_field] at hf
  have hunit := congrFun hf ()
  norm_num [dependentNetwork, dependentRates, two] at hunit

private theorem three_not_steady :
    three ∉ positiveSteadyStates dependentNetwork dependentRates := by
  intro h
  have hunit := congrFun h ()
  simp only [formationRate, sum_pair] at hunit
  norm_num [dependentNetwork, dependentRates, three] at hunit

open Classical in
private theorem dependent_not_independent :
    ¬ iSupIndep (fun i => (subnetwork dependentNetwork id i).stoichiometricSubspace) := by
  intro hind
  have heq := (positiveSteadyStates_decomposition dependentNetwork dependentRates id).2 hind
  exact two_not_common (heq.symm ▸ two_steady)

end DomainsTest.Biology.FeinbergDecomposition
