/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.WeightedEfficiency
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for weighted efficiency and weighted cost

A three-vertex network with off-diagonal weights `1`, `1 / 2` and `3 / 4`, each in both
directions, and diagonal weights `5`: the factor-of-two hypothesis is tight for the pair
`1`, `1 / 2`, and the diagonal weights lie outside the hypotheses, so the value `3 / 4`
confirms the diagonal is excluded from both means. The instance applies
`weightedGlobalEfficiency_eq_weightedCost` and evaluates both sides directly from their
definitions, checking the theorem against the independent value `3 / 4`.

Source: C. E. Ginestet, T. E. Nichols, E. T. Bullmore and A. Simmons,
"Brain network analysis: separating cost from topology using cost-integration",
PLoS ONE 6(7) (2011), e21570, Proposition 2,
https://doi.org/10.1371/journal.pone.0021570.
-/

namespace DomainsTest.Biology.WeightedEfficiency

open WantedExt.Biology.WeightedEfficiencyWanted

private noncomputable def wTest : Fin 3 → Fin 3 → ℝ := fun i j =>
  if i = j then 5
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 2
  else 3 / 4

private noncomputable def dTest : Fin 3 → Fin 3 → ℝ := fun i j => 1 / wTest i j

private theorem hsymm_test : ∀ i j : Fin 3, i ≠ j → wTest i j = wTest j i := by
  intro i j _
  fin_cases i <;> fin_cases j <;> simp [wTest]

private theorem hbound_test : ∀ i j : Fin 3, i ≠ j → 1 / 2 ≤ wTest i j ∧ wTest i j ≤ 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [wTest] <;> norm_num

private theorem hweights_test : ∀ i j : Fin 3, i ≠ j → 0 < wTest i j ∧ wTest i j ≤ 1 :=
  fun i j hij => ⟨lt_of_lt_of_le (by norm_num) (hbound_test i j hij).1,
    (hbound_test i j hij).2⟩

private theorem hfactor_test :
    ∀ i j u v : Fin 3, i ≠ j → u ≠ v → wTest i j ≤ 2 * wTest u v := by
  intro i j u v hij huv
  have h1 := (hbound_test i j hij).2
  have h2 := (hbound_test u v huv).1
  linarith

private theorem dart_ge_one_test (e : (⊤ : SimpleGraph (Fin 3)).Dart) :
    (1 : ℝ) ≤ 1 / wTest e.fst e.snd := by
  have hpos : 0 < wTest e.fst e.snd := (hweights_test _ _ e.fst_ne_snd).1
  have hle : wTest e.fst e.snd ≤ 1 := (hweights_test _ _ e.fst_ne_snd).2
  have h := one_div_le_one_div_of_le hpos hle
  simpa using h

private theorem one_div_le_pathLength_test (i j : Fin 3) (hij : i ≠ j)
    (p : (⊤ : SimpleGraph (Fin 3)).Path i j) :
    1 / wTest i j ≤ pathLength wTest p := by
  have hdirect : 1 / wTest i j ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (hbound_test i j hij).1
    simpa using h
  by_cases hlen0 : p.val.length = 0
  · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen0) hij
  by_cases hlen1 : p.val.length = 1
  · have hadj : (⊤ : SimpleGraph (Fin 3)).Adj i j :=
      SimpleGraph.Walk.adj_of_length_eq_one hlen1
    have heq : p.val = hadj.toWalk :=
      SimpleGraph.Walk.eq_of_length_le_one hlen1.le
        (SimpleGraph.Adj.length_toWalk hadj).le
    have hpath : pathLength wTest p = 1 / wTest i j := by
      unfold pathLength
      rw [heq, SimpleGraph.Adj.darts_toWalk]
      simp
    rw [hpath]
  · have hlen2 : 2 ≤ p.val.length := by omega
    have hmem : ∀ x ∈ p.val.darts.map (fun e => 1 / wTest e.fst e.snd), (1 : ℝ) ≤ x := by
      intro x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact dart_ge_one_test e
    have hsum := List.length_nsmul_le_sum _ _ hmem
    rw [List.length_map, SimpleGraph.Walk.length_darts, nsmul_eq_mul, mul_one] at hsum
    have hk : (2 : ℝ) ≤ (p.val.length : ℝ) := by exact_mod_cast hlen2
    unfold pathLength
    linarith

private theorem hdist_test : ∀ i j : Fin 3, i ≠ j →
    IsLeast (Set.range (pathLength wTest : (⊤ : SimpleGraph (Fin 3)).Path i j → ℝ))
      (dTest i j) := by
  intro i j hij
  have hdir : pathLength wTest
      (SimpleGraph.Path.singleton ((SimpleGraph.top_adj i j).mpr hij)) = 1 / wTest i j := by
    unfold pathLength
    rw [SimpleGraph.Path.singleton_coe, SimpleGraph.Walk.darts_cons,
      SimpleGraph.Walk.darts_nil]
    simp
  refine ⟨⟨_, by simpa [dTest] using hdir⟩, ?_⟩
  intro x hx
  obtain ⟨p, rfl⟩ := hx
  simpa [dTest] using one_div_le_pathLength_test i j hij p

private theorem instance_eq : weightedGlobalEfficiency dTest = weightedCost wTest :=
  weightedGlobalEfficiency_eq_weightedCost (Fin 3) (by decide) wTest dTest
    hsymm_test hweights_test hdist_test hfactor_test

private theorem cost_value : weightedCost wTest = 3 / 4 := by
  have hoff : (Finset.univ : Finset (Fin 3)).offDiag
      = {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} := by decide
  have hcard3 : Fintype.card (Fin 3) = 3 := by decide
  unfold weightedCost
  rw [hoff, hcard3,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [wTest]

private theorem efficiency_value : weightedGlobalEfficiency dTest = 3 / 4 := by
  have hoff : (Finset.univ : Finset (Fin 3)).offDiag
      = {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} := by decide
  have hcard3 : Fintype.card (Fin 3) = 3 := by decide
  unfold weightedGlobalEfficiency
  rw [hoff, hcard3,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [dTest, one_div_one_div]
  norm_num [wTest]

example : weightedGlobalEfficiency dTest = weightedCost wTest := instance_eq

example : weightedCost wTest = 3 / 4 := cost_value

example : weightedGlobalEfficiency dTest = 3 / 4 := efficiency_value

example : weightedGlobalEfficiency dTest = 3 / 4 := instance_eq.trans cost_value

end DomainsTest.Biology.WeightedEfficiency
