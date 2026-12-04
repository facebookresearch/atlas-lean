/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore
public import MathlibExt.GameTheory.ShapleyRandomOrder
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The facility location cost game of Jain and Mahdian: Shapley shares outside a nonempty core

The cost game of Jain and Mahdian's Example 15.2 has agents `a = 0`, `b = 1`, `c = 2` and costs
`c(a) = 4`, `c(b) = 3`, `c(c) = 3`, `c(ab) = 6`, `c(bc) = 4`, `c(ac) = 7` and `c(abc) = 8`
(`facilityCost`, from the table `facilityCostNat`). Averaging the incremental costs of the six
orders gives the Shapley cost shares `(23/6, 11/6, 7/3)` (`shapleyFormula_facilityCost`, their
Example 15.24). These charge `{b, c}` a total of `25/6`, more than its cost `4`, so the Shapley
shares are not in the cost core (`not_isGammaCore_shapleyFormula_facilityCost`), although the cost
core is nonempty (their Example 15.4): it contains `(4, 2, 2)` and `(4, 1, 3)`, the incremental
shares of the orders `a, b, c` and `c, b, a`. Cost-core membership is `IsGammaCore c 1`: shares add
up to at least `c(abc)` and no coalition pays more than its cost.

## References

* K. Jain and M. Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge University
  Press (2007), Examples 15.2 (p. 387), 15.4 (pp. 387–388) and 15.24 (p. 403), Definition 15.3,
  §15.6.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FacilityCostShapley

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.ApproximateCore

/-- **The cost table of Jain and Mahdian's Example 15.2**, indexed by which of `a = 0`, `b = 1`
and `c = 2` belong to the coalition. -/
def facilityCostNat (S : Finset (Fin 3)) : ℕ :=
  match decide ((0 : Fin 3) ∈ S), decide ((1 : Fin 3) ∈ S), decide ((2 : Fin 3) ∈ S) with
  | false, false, false => 0
  | true, false, false => 4
  | false, true, false => 3
  | false, false, true => 3
  | true, true, false => 6
  | false, true, true => 4
  | true, false, true => 7
  | true, true, true => 8

/-- **The facility location cost game of Jain and Mahdian's Example 15.2**, as a normalized
real-valued game whose worths are the costs. -/
noncomputable def facilityCost : CoopGame (Fin 3) where
  charFun S := by
    classical
    exact (facilityCostNat (univ.filter (· ∈ S)) : ℝ)
  empty := by
    have h : facilityCostNat ∅ = 0 := rfl
    simp [h]

/-- The cost of a finite coalition is read from the table. -/
theorem facilityCost_charFun_coe (T : Finset (Fin 3)) :
    facilityCost.charFun ↑T = (facilityCostNat T : ℝ) := by
  classical
  have h : univ.filter (· ∈ (T : Set (Fin 3))) = T := by
    ext i
    simp
  simp only [facilityCost]
  congr 1
  convert congrArg facilityCostNat h

/-- The six coalition costs and the grand-coalition cost `8`. -/
theorem facilityCost_table :
    facilityCost.charFun ↑({0} : Finset (Fin 3)) = 4 ∧
    facilityCost.charFun ↑({1} : Finset (Fin 3)) = 3 ∧
    facilityCost.charFun ↑({2} : Finset (Fin 3)) = 3 ∧
    facilityCost.charFun ↑({0, 1} : Finset (Fin 3)) = 6 ∧
    facilityCost.charFun ↑({1, 2} : Finset (Fin 3)) = 4 ∧
    facilityCost.charFun ↑({0, 2} : Finset (Fin 3)) = 7 ∧
    facilityCost.charFun Set.univ = 8 := by
  simp only [← coe_univ, facilityCost_charFun_coe]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast

/-- The coalition `{b, c}` costs `4`. -/
theorem facilityCost_charFun_bc : facilityCost.charFun ↑({1, 2} : Finset (Fin 3)) = 4 :=
  facilityCost_table.2.2.2.2.1

/-- The table is monotone: a larger coalition never costs less. -/
theorem facilityCostNat_mono :
    ∀ S T : Finset (Fin 3), S ⊆ T → facilityCostNat S ≤ facilityCostNat T := by
  decide

/-- **Incremental costs of the six orders.** Summed over the six orders of arrival, the
incremental costs of `a`, `b` and `c` are `23`, `11` and `14`. -/
theorem sum_incrementalCost_orders : ∀ i : Fin 3,
    ∑ e : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
      (facilityCostNat (insert i (predecessors e i)) - facilityCostNat (predecessors e i)) =
        ![23, 11, 14] i := by
  decide

/-- **The Shapley cost shares are `(23/6, 11/6, 7/3)`** (Jain and Mahdian, Example 15.24): the
average over the six orders of the incremental costs. -/
theorem shapleyFormula_facilityCost : shapleyFormula facilityCost = ![23 / 6, 11 / 6, 7 / 3] := by
  have hmarg (e : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (i : Fin 3) :
      facilityCost.charFun ↑(insert i (predecessors e i)) -
          facilityCost.charFun ↑(predecessors e i) =
        ((facilityCostNat (insert i (predecessors e i)) - facilityCostNat (predecessors e i) :
          ℕ) : ℝ) := by
    rw [facilityCost_charFun_coe, facilityCost_charFun_coe,
      Nat.cast_sub (facilityCostNat_mono _ _ (subset_insert _ _))]
  have hfact : ((Fintype.card (Fin 3)).factorial : ℝ) = 6 := by
    simp [Nat.factorial]
  funext i
  have hsum : (∑ e : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
      ((facilityCostNat (insert i (predecessors e i)) - facilityCostNat (predecessors e i) :
        ℕ) : ℝ)) / 6 = ![23 / 6, 11 / 6, 7 / 3] i := by
    rw [← Nat.cast_sum, sum_incrementalCost_orders]
    fin_cases i <;> norm_num
  rw [shapleyFormula_eq_average_marginal, hfact, ← hsum]
  congr 1
  exact sum_congr rfl fun e _ => hmarg e i

/-- **The Shapley shares charge `{b, c}` more than its cost**: `11/6 + 7/3 = 25/6 > 4`. -/
theorem facilityCost_charFun_bc_lt_shapleyFormula :
    facilityCost.charFun ↑({1, 2} : Finset (Fin 3)) <
      ∑ i ∈ ({1, 2} : Finset (Fin 3)), shapleyFormula facilityCost i := by
  rw [facilityCost_charFun_bc, shapleyFormula_facilityCost, sum_pair (by decide)]
  norm_num

/-- **The Shapley cost shares are not in the cost core**: the coalition `{b, c}` rejects them. -/
theorem not_isGammaCore_shapleyFormula_facilityCost :
    ¬ IsGammaCore facilityCost 1 (shapleyFormula facilityCost) :=
  fun h => absurd (h.noOvercharge {1, 2}) (not_le.mpr facilityCost_charFun_bc_lt_shapleyFormula)

/-- Shares given by natural numbers are in the cost core when they cover the grand cost and no
coalition pays more than its table cost. -/
private theorem isGammaCore_of_nat (a : Fin 3 → ℕ)
    (hbudget : facilityCostNat univ ≤ ∑ j, a j)
    (hcap : ∀ S : Finset (Fin 3), ∑ j ∈ S, a j ≤ facilityCostNat S) :
    IsGammaCore facilityCost 1 (fun j => (a j : ℝ)) := by
  refine ⟨?_, fun S => ?_⟩
  · rw [one_mul, ← coe_univ, facilityCost_charFun_coe]
    exact_mod_cast hbudget
  · rw [facilityCost_charFun_coe]
    exact_mod_cast hcap S

/-- **`(4, 2, 2)` is in the cost core** (the incremental shares of the order `a, b, c`). -/
theorem isGammaCore_facilityCost_abc : IsGammaCore facilityCost 1 ![4, 2, 2] := by
  have h := isGammaCore_of_nat ![4, 2, 2] (by decide) (by decide)
  convert h using 1
  funext j
  fin_cases j <;> simp

/-- **`(4, 1, 3)` is in the cost core** (the incremental shares of the order `c, b, a`). -/
theorem isGammaCore_facilityCost_cba : IsGammaCore facilityCost 1 ![4, 1, 3] := by
  have h := isGammaCore_of_nat ![4, 1, 3] (by decide) (by decide)
  convert h using 1
  funext j
  fin_cases j <;> simp

/-- **A nonempty cost core need not contain the Shapley cost shares.** -/
theorem exists_isGammaCore_and_not_isGammaCore_shapleyFormula :
    (∃ α, IsGammaCore facilityCost 1 α) ∧
      ¬ IsGammaCore facilityCost 1 (shapleyFormula facilityCost) :=
  ⟨⟨_, isGammaCore_facilityCost_abc⟩, not_isGammaCore_shapleyFormula_facilityCost⟩

end MathlibExt.GameTheory.FacilityCostShapley
