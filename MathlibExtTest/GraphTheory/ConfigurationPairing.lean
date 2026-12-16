/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ConfigurationPairing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for labelled pairings and their graph law

Two vertices of degree two give three pairings but only two matrices: one has two loops,
the other has two parallel edges. This tests the doubled diagonal and the distinction
between a uniform pairing and a uniform multigraph.
-/

namespace ConfigurationPairingTest

open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted Finset
open scoped ENNReal

private abbrev V := Fin 2
private def d (_ : V) : ℕ := 2
private def loops (i j : V) : ℕ := if i = j then 2 else 0
private def parallel (i j : V) : ℕ := if i = j then 0 else 2
private noncomputable abbrev P := (undirectedConfigurationModel d 2 (by decide)).val

-- Verify the two fiber sizes independently by enumerating just four labelled stubs.
private theorem fiber_counts : Fintype.card (Matching d) = 3 ∧
    (univ.filter (fun σ : Matching d ↦ mult σ = loops)).card = 1 ∧
    (univ.filter (fun σ : Matching d ↦ mult σ = parallel)).card = 2 := by decide

example : (P loops).toReal = 1 / 3 ∧ (P parallel).toReal = 2 / 3 := by
  obtain ⟨den, one, two⟩ := fiber_counts
  have l := (configurationModel_support d 2 (by decide) loops).2
  have r := (configurationModel_support d 2 (by decide) parallel).2
  change P loops = _ at l; change P parallel = _ at r
  rw [l, r, den, one, two]; norm_num

-- The all-ones matrix satisfies the row sums and symmetry but has an odd diagonal.
example : P (fun _ _ ↦ 1) = 0 := by
  by_contra h
  have parity := ((configurationModel_support d 2 (by decide) (fun _ _ ↦ 1)).1.mp h).2.2 0
  exact (by decide : ¬ Even 1) parity

-- The mean off-diagonal entry is 4/3: it is not the probability of adjacency (2/3).
example (U : PMF (Matching d)) (hU : ∀ σ, U σ = (Fintype.card (Matching d) : ℝ≥0∞)⁻¹) :
    (∑ σ, (U σ).toReal * mult σ (0 : V) 1) = 4 / 3 ∧
    (∑ σ, (U σ).toReal * mult σ (0 : V) 0) = 2 / 3 := by
  constructor
  · rw [configurationModel_expected_entry d 2 (by decide) U hU]; norm_num [d]
  · rw [configurationModel_expected_entry d 2 (by decide) U hU]; norm_num [d]

-- Two prescribed disjoint pairs among eight stubs leave three pairings, not one.
private def eight (_ : Fin 1) : ℕ := 8
open scoped Classical in
example (S : Finset (HalfEdge eight)) (card : S.card = 4) (π : Equiv.Perm S)
    (hp : ∀ x, π x ≠ x ∧ π (π x) = x) (U : PMF (Matching eight))
    (uniform : ∀ σ, U σ = (Fintype.card (Matching eight) : ℝ≥0∞)⁻¹) :
    let event := fun σ : Matching eight ↦ decide (∀ x : S, σ.val x.val = (π x).val)
    (univ.filter (fun σ : Matching eight ↦ event σ = true)).card = 3 ∧
      ((U.map event) true).toReal = 1 / 35 := by
  intro event
  have law := configurationModel_prescribed_pairs eight 4 (by decide) S 2 card π hp U uniform
  let D (j : ℕ) := ∏ i ∈ range j, (2 * i + 1)
  change _ ∧ _ = D (4 - 2) ∧ (U.map event) true = (D (4 - 2) : ℝ≥0∞) / D 4 at law
  rw [show D (4 - 2) = 3 by decide, show D 4 = 105 by decide] at law
  exact ⟨law.2.1, by rw [law.2.2]; norm_num⟩

-- If every vertex is isolated there is exactly one empty pairing and the zero matrix has mass one.
example : ((undirectedConfigurationModel (fun _ : Fin 3 ↦ 0) 0 (by simp)).val
    (fun _ _ ↦ 0)) = 1 := by
  rw [(configurationModel_support (fun _ : Fin 3 ↦ 0) 0 (by simp) (fun _ _ ↦ 0)).2]
  rw [show Fintype.card (Matching (fun _ : Fin 3 ↦ 0)) = 1 by decide]
  have num : (univ.filter
      (fun σ : Matching (fun _ : Fin 3 ↦ 0) ↦ mult σ = fun _ _ ↦ 0)).card = 1 := by decide
  rw [num]; norm_num

-- With degrees (2,2,1,1), swapping the two labelled leaves gives two different simple paths.
-- Each accounts for four of the fifteen pairings, not for half the unconditioned probability.
private def pathDeg (v : Fin 4) : ℕ := if v < 2 then 2 else 1
private def pathMat (swap : Bool) (i j : Fin 4) : ℕ :=
  let a : Fin 4 := if swap then 3 else 2
  let b : Fin 4 := if swap then 2 else 3
  if (i = 0 ∧ (j = 1 ∨ j = a)) ∨ (i = 1 ∧ (j = 0 ∨ j = b)) ∨
      (j = 0 ∧ i = a) ∨ (j = 1 ∧ i = b) then 1 else 0

example (swap : Bool) :
    ((undirectedConfigurationModel pathDeg 3 (by decide)).val (pathMat swap)).toReal = 4 / 15 := by
  have sym : ∀ b i j, pathMat b i j = pathMat b j i := by decide
  have row : ∀ b i, ∑ j, pathMat b i j = pathDeg i := by decide
  have diag : ∀ b i, pathMat b i i = 0 := by decide
  have simple : ∀ b i j, pathMat b i j ≤ 1 := by decide
  rw [(configurationModel_simple_mass pathDeg 3 (by decide) (pathMat swap)
    (sym swap) (row swap) (diag swap) (simple swap)).2]
  rw [show (∏ i, (pathDeg i).factorial) = 4 by decide,
    show (∏ i ∈ range 3, (2 * i + 1)) = 15 by decide]; norm_num

-- Mixed loops, a doubled edge, a pendant edge and an isolated vertex in the same realization.
private def mixed (i j : Fin 4) : ℕ :=
  if i = 0 ∧ j = 0 then 2 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
private def mixedDeg (v : Fin 4) : ℕ :=
  if v = 0 then 4 else if v = 1 then 3 else if v = 2 then 1 else 0

example : (undirectedConfigurationModel mixedDeg 4 (by decide)).val mixed ≠ 0 :=
  (configurationModel_support mixedDeg 4 (by decide) mixed).1.mpr (by decide)

end ConfigurationPairingTest
