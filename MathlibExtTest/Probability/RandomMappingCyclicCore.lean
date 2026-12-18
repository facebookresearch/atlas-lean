/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingCyclicCore
import Mathlib.Tactic

/-! # Cyclic cores of small mappings -/

open Finset Function MeasureTheory MathlibExt.Probability.RandomMappingCore
open scoped ENNReal
namespace MathlibExtTest.RandomMappingCyclicCore

-- Enumerate actual endofunctions, without evaluating a measure, to check all three
-- possible sizes of the global cyclic set. On the identity each individual orbit
-- has only one vertex, although the global core has three.
example : (univ.filter (fun f : Fin 3 → Fin 3 ↦ (core f univ).card = 1)).card = 9 ∧
    (univ.filter (fun f : Fin 3 → Fin 3 ↦ (core f univ).card = 2)).card = 12 ∧
    (univ.filter (fun f : Fin 3 → Fin 3 ↦ (core f univ).card = 3)).card = 6 := by decide +kernel
example : (core (id : Fin 3 → Fin 3) univ).card = 3 ∧ (id^[1]) (0 : Fin 3) = 0 := by decide +kernel

-- A cycle that leaves U and comes back is not a cycle contained in U. Thus in
-- general the induced core is strictly smaller than the intersection with U.
example : let f : Fin 3 → Fin 3 := ![2, 1, 0]
    core f univ = univ ∧ core f {0, 1} = {1} := by decide +kernel

private noncomputable def w : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
private noncomputable def q : PMF (Fin 3) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg]; norm_num [w, Fin.sum_univ_succ]
  intro i _; fin_cases i <;> norm_num [w])
private lemma atom (i : Fin 3) : q.toMeasure.real {i} = w i := by
  have nn : 0 ≤ w i := by fin_cases i <;> norm_num [w]
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [q, ENNReal.toReal_ofReal nn]
private noncomputable abbrev M := Measure.pi (fun _ : Fin 3 ↦ q.toMeasure)

-- Unequal successor weights. The event that exactly 0 and 1 are cyclic is
-- not the event that both rows choose values in {0,1}: they must form a permutation,
-- and the third row must not form a cycle outside. The latter contributes 5/6.
example : M.real {f | core f univ = ({0, 1} : Finset (Fin 3))} = 5 / 18 ∧
    M.real {f | core f ({2} : Finset (Fin 3)) = ∅} = 5 / 6 := by
  rw [exact_set, acyclic_probability]; norm_num [atom, w, Nat.factorial, Finset.prod_insert]

-- The upper tail of the *whole* cyclic count agrees with the distinct-draw
-- event, even for biased weights. Here the nonuniform and uniform tails differ.
example : M.real {f | 3 ≤ (core f univ).card} = 1 / 6 ∧
    (Measure.pi (fun _ : Fin 3 ↦ (PMF.uniformFintype (Fin 3)).toMeasure)).real
      {f | 3 ≤ (core f univ).card} = 2 / 9 := by
  have full : (univ : Finset (Fin 3)).powersetCard 3 = {univ} := by decide +kernel
  rw [cyclic_tail, uniform_tail, full]
  norm_num [Fintype.card_fin, Nat.factorial, Nat.descFactorial, atom, w, Fin.prod_univ_succ]

-- Zero-mass vertices never become cyclic. The sole atom is both a certain
-- fixed point and the entire cyclic set; no conditional probability is needed.
example : (Measure.pi (fun _ : Fin 2 ↦ Measure.dirac (0 : Fin 2))).real
    {f | core f univ = {0}} = 1 := by
  rw [exact_set]; norm_num [measureReal_def]

end MathlibExtTest.RandomMappingCyclicCore
