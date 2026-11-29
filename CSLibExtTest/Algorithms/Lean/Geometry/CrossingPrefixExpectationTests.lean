/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CrossingPrefixExpectation
import CSLibExt.Algorithms.Lean.Random.RandomlyPermute.Probability
import Mathlib.Tactic.NormNum

/-!
# Tests of the expected crossing count in an insertion prefix

Enumerate the six orders on three labels without the crossing-expectation theorem. For the
single crossing `{0, 1}` exactly two orders have both labels in the first two positions;
no order contributes at lengths zero or one, and every order contributes at length three.
Also check the empty crossing set and use the theorem with two crossing pairs.
-/

open scoped BigOperators ENNReal
open Cslib.Algorithms.Lean.TimeM

namespace Cslib.Algorithms.Lean.Geometry

private def orders : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2]

private theorem orders_nodup : orders.Nodup := by decide +kernel

private theorem orders_toFinset : orders.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup orders_nodup, Fintype.card_perm, Fintype.card_fin]
  decide

private def crossings : Finset (Sym2 (Fin 3)) := {s(0, 1)}

private def twoCrossings : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}

private def countIn (E : Finset (Sym2 (Fin 3))) (r : ℕ) (order : List (Fin 3)) : ℕ :=
  (E.filter fun e => e.toFinset ⊆ (order.take r).toFinset).card

private noncomputable def mean (E : Finset (Sym2 (Fin 3))) (r : ℕ) : ℝ :=
  ((uniformPermutation (List.finRange 3)).expectENN
    (fun order => (countIn E r order : ℝ≥0∞))).toReal

private def total (E : Finset (Sym2 (Fin 3))) (r : ℕ) : ℕ :=
  (orders.map fun σ => countIn E r (List.ofFn fun i => σ i)).sum

private theorem mean_eq (E : Finset (Sym2 (Fin 3))) (r : ℕ) :
    mean E r = (6 : ℝ)⁻¹ * (total E r : ℝ) := by
  let xs : Vector (Fin 3) 3 := Vector.ofFn id
  have hxs : xs.toList = List.finRange 3 := by decide
  rw [mean, ← hxs, ← randomlyPermuteDistribution_map_toList,
    randomlyPermuteDistribution_eq_map_uniform, PMF.map_comp, PMF.expectENN_map,
    PMF.expectENN_eq_sum]
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin,
    Function.comp_def]
  rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
  simp only [xs, Vector.getElem_ofFn, id_eq, Vector.toList_ofFn, ENNReal.toReal_natCast]
  rw [← orders_toFinset, ← Nat.cast_sum, List.sum_toFinset _ orders_nodup]
  rfl

example : mean crossings 0 = 0 ∧ mean crossings 1 = 0 ∧ mean crossings 3 = 1 := by
  rw [mean_eq crossings 0, mean_eq crossings 1, mean_eq crossings 3,
    show total crossings 0 = 0 by decide +kernel,
    show total crossings 1 = 0 by decide +kernel,
    show total crossings 3 = 6 by decide +kernel]
  norm_num

example : mean crossings 2 = 1 / 3 := by
  rw [mean_eq, show total crossings 2 = 2 by decide +kernel]
  norm_num

example : mean crossings 2 =
      (crossings.card : ℝ) * ((3 - 2 : ℕ).choose (2 - 2) : ℝ) / (3 : ℕ).choose 2 ∧
    mean crossings 2 = (crossings.card : ℝ) * (2 * (2 - 1) / (3 * (3 - 1))) := by
  rw [mean_eq, show total crossings 2 = 2 by decide +kernel,
    show crossings.card = 1 by decide, show (3 : ℕ).choose 2 = 3 by decide]
  norm_num

example : mean ∅ 2 = 0 := by
  rw [mean_eq, show total ∅ 2 = 0 by decide +kernel]
  norm_num

-- A separate client: the two crossing pairs share label `1`, so no independence is assumed.
example : mean twoCrossings 2 = 2 / 3 := by
  have hE : ∀ e ∈ twoCrossings, ¬ e.IsDiag := by
    intro e he
    simp only [twoCrossings, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide +kernel
  have h := ((expected_prefix_crossing_count (n := 3) (r := 2) (by decide) (by decide)
    twoCrossings hE).2 (by decide)).2
  change mean twoCrossings 2 = _ at h
  rw [show twoCrossings.card = 2 by decide +kernel] at h
  convert h using 1; norm_num

#print axioms expected_prefix_crossing_count

end Cslib.Algorithms.Lean.Geometry
