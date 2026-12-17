/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.IteratedHammingProducts

open InformationTheory.EliasProduct Finset Matrix

-- A concrete outer factor for the one - step theorem (not a substitute Hamming family).
private def rep : Factor 3 1 :=
  ⟨fun x _ ↦ x 0, fun y _ ↦ (y 0 && y 1) || (y 0 && y 2) || (y 1 && y 2)⟩
private theorem rep_one : rep.CorrectsOne := by decide

-- Both bits in row 1 are incorrect. They count as one row error; the two columns recover
-- their distinct original bits. Two whole corrupted rows need not be correctable.
example : let x : Fin 1 × Fin 2 → Bool := fun u ↦ decide (u.2 = 0)
    let w (i : Fin 3) (j : Fin 2) := if i = 1 then !(x (0, j)) else x (0, j)
    (fun aj : Fin 1 × Fin 2 ↦ rep.dec (fun i ↦ w i aj.2) aj.1) = x := by
  intro x w
  apply single_row rep rep_one
  have onlyRow (i : Fin 3) (h : w i ≠ fun j ↦ rep.enc (fun a ↦ x (a, j)) i) : i = 1 := by
    by_contra hi; apply h; funext j; simp [w, rep, hi]
  apply card_le_one.mpr; intro i hi j hj
  simp only [mem_filter, mem_univ, true_and] at hi hj
  exact (onlyRow i hi).trans (onlyRow j hj).symm

-- The intersection term is genuinely quadratic: for independent fair binary row errors,
-- both of two rows fail with probability exactly 1 / 4.
example : let p := PMF.uniformFintype Bool
    ((rows (fun _ : Fin 2 ↦ p)).toOuterMeasure {fun _ : Fin 2 ↦ true}).toReal = 1 / 4 := by
  intro p
  rw [PMF.toOuterMeasure_apply_singleton]
  simp [rows, p, PMF.uniformFintype_apply]
  norm_num

-- Nonzero BSC choice satisfying the sufficient criterion.
example : ∃ p : PMF Bool, 0 < (p true).toReal ∧ 4 ^ 5 * (21 * (p true).toReal ^ 2) < 1 := by
  let p := PMF.ofFintype (fun b : Bool ↦ if b then 1 / 256 else 255 / 256) (by
    rw [Fintype.sum_bool]; change (1 : ENNReal) / 256 + 255 / 256 = 1
    rw [ENNReal.div_add_div_same]; norm_num [ENNReal.div_self])
  refine ⟨p, ?_⟩
  norm_num [p, PMF.ofFintype_apply, ENNReal.toReal_div]
