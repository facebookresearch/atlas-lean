/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.CombinatorialAuctionSubmodularity
import CSLibExt.Algorithms.Lean.Query.BundleQuery
import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchy
import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionSeparations
import Mathlib.Tactic.NormNum

namespace Cslib.Algorithms.Lean.Submodularity

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

-- The empty ground set still admits a support for its sole normalized valuation.
example : IsXOS (fun _ : Finset Empty => (0 : ℝ)) := by
  apply isXOS_of_union_inter_le <;> simp [Monotone]

-- Capping the weights (2, 2, 4) at 4 gives an XOS valuation even though it is not GS.
example : IsXOS submodularNotGS ∧ ¬ IsGrossSubstitutes submodularNotGS :=
  ⟨isXOS_of_union_inter_le submodularNotGS_empty (fun _ _ h => submodularNotGS_mono h)
     submodularNotGS_submodular, submodularNotGS_not_isGrossSubstitutes⟩

-- The GS diminishing-marginals theorem supplies the coverage predicate directly; this
-- implication is due to Gul and Stacchetti, J. Econ. Theory 87 (1999), 95–124.
example : MaxNTimesCoverage.IsSubmodular
    (fun S : Finset Bool => ∑ j ∈ S, if j then (7 : ℝ) else 2) := by
  have hm : Monotone (fun S : Finset Bool => ∑ j ∈ S, if j then (7 : ℝ) else 2) := by
    intro S T hST
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ => by cases j <;> norm_num
  exact fun _ _ _ hST hj => (isGrossSubstitutes_sum _).diminishing_marginal hm hST hj

/-! ### A coverage function on three sets

The sets `C₀ = {0, 1}`, `C₁ = {1, 2}` and `C₂ = {2}` of the elements `Fin 3`, each element of
weight one: `cover j i = 1` when `C_j` contains `i`. The coverage function
`S ↦ |⋃_{j ∈ S} C_j|` is submodular, and `submodular_xos_subadditive` makes it the maximum of
nonnegative additive functions; three of them suffice, the marginal values along the orders
`(0, 1, 2)`, `(0, 2, 1)` and `(1, 0, 2)`. At the prices `(1, 2, 0)` the only demanded bundle is
`{0, 2}`. -/

private def cover : Fin 3 → Fin 3 → ℕ := ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]

private noncomputable def coverage : Finset (Fin 3) → ℝ :=
  MaxNTimesCoverage.nCoverage (fun _ => 1) cover 1

private def coverageNat (S : Finset (Fin 3)) : ℕ :=
  ∑ i, if 1 ≤ MaxNTimesCoverage.coverCount cover S i then 1 else 0

private theorem coverage_eq (S : Finset (Fin 3)) : coverage S = coverageNat S := by
  simp [coverage, coverageNat, MaxNTimesCoverage.nCoverage]

private theorem coverage_isSubmodular : MaxNTimesCoverage.IsSubmodular coverage :=
  MaxNTimesCoverage.isSubmodular_nCoverage_one (fun _ => zero_le_one) cover

private theorem coverage_monotone : Monotone coverage :=
  fun _ _ h => MaxNTimesCoverage.nCoverage_mono (fun _ => zero_le_one) cover 1 h

private theorem coverage_empty : coverage ∅ = 0 := by
  simp [coverage_eq, coverageNat, MaxNTimesCoverage.coverCount]

-- The coverage function is a maximum of nonnegative additive functions.
example : ∃ (W : Finset (Fin 3 → ℝ)) (hW : W.Nonempty), (∀ a ∈ W, ∀ x, 0 ≤ a x) ∧
    ∀ S, coverage S = W.sup' hW fun a => ∑ x ∈ S, a x :=
  submodular_xos_subadditive.1 coverage_empty coverage_monotone coverage_isSubmodular

-- Its values: one, two or three covered elements.
example : coverage {0} = 2 ∧ coverage {2} = 1 ∧ coverage {1, 2} = 2 ∧ coverage Finset.univ = 3 := by
  have h : coverageNat {0} = 2 ∧ coverageNat {2} = 1 ∧ coverageNat {1, 2} = 2 ∧
      coverageNat Finset.univ = 3 := by
    decide
  simp only [coverage_eq]
  exact_mod_cast h

-- Three explicit additive functions: `(2, 1, 0)`, `(2, 0, 1)` and `(1, 2, 0)`.
example (S : Finset (Fin 3)) :
    coverage S = max (∑ x ∈ S, (![2, 1, 0] x : ℝ))
      (max (∑ x ∈ S, (![2, 0, 1] x : ℝ)) (∑ x ∈ S, (![1, 2, 0] x : ℝ))) := by
  have key : ∀ S : Finset (Fin 3), coverageNat S = max (∑ x ∈ S, (![2, 1, 0] x : ℕ))
      (max (∑ x ∈ S, (![2, 0, 1] x : ℕ)) (∑ x ∈ S, (![1, 2, 0] x : ℕ))) := by
    decide
  have hcast (a b c : ℕ) (x : Fin 3) : ((![a, b, c] x : ℕ) : ℝ) = ![(a : ℝ), b, c] x := by
    fin_cases x <;> rfl
  rw [coverage_eq, key S]
  push_cast
  simp only [hcast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]

-- A demand query at the nonnegative prices `(1, 2, 0)` has the unique answer `{0, 2}`.
example (S : Finset (Fin 3)) :
    S ∈ demand coverage (fun j => ((![1, 2, 0] j : ℕ) : ℝ)) ↔ S = {0, 2} := by
  rw [show coverage = fun T => (coverageNat T : ℝ) from funext coverage_eq,
    mem_demand_natCast_iff]
  revert S
  decide

-- The same answer in the query model of bundle valuations, and a value query.
example : Cslib.Query.BundleQuery.IsDemand coverage (fun j => ((![1, 2, 0] j : ℕ) : ℝ)) {0, 2} := by
  have h : ({0, 2} : Finset (Fin 3)) ∈ demand coverage (fun j => ((![1, 2, 0] j : ℕ) : ℝ)) := by
    rw [show coverage = fun T => (coverageNat T : ℝ) from funext coverage_eq,
      mem_demand_natCast_iff]
    decide
  exact h

example (S : Finset (Fin 3)) :
    Cslib.Query.BundleQuery.valueOracle coverage (.value S) = coverage S := rfl

end Cslib.Algorithms.Lean.Submodularity
