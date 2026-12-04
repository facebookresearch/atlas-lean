/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.FiniteMenuChoice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A posted lottery versus a deterministic option at a utility tie

Label 0 is opt-out, label 1 wins a service with probability one half at expected price 1,
and label 2 supplies it surely at price 3. A buyer worth 4 gets utility 1 from either
paid label. The higher expected payment selects label 2. At value 3 the lottery strictly
wins even though its price is lower. An extra test resolves equal utility and price by label.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteMenuChoice

noncomputable section

open MathlibExt.GameTheory.MechanismDesign.FiniteMenu

private def quantity (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1 / 2 else 1
private def price (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1 else 3
private def utility (v : ℝ) (i : Fin 3) : ℝ := v * quantity i - price i

private theorem selected_four : select Finset.univ Finset.univ_nonempty (utility 4) price = 2 := by
  rw [select_eq_iff]
  refine ⟨Finset.mem_univ _, fun j _ ↦ ?_⟩
  fin_cases j <;> norm_num [score, Prod.Lex.toLex_le_toLex, utility, quantity, price]

example : select Finset.univ Finset.univ_nonempty (utility 3) price = 1 := by
  rw [select_eq_iff]
  refine ⟨Finset.mem_univ _, fun j _ ↦ ?_⟩
  fin_cases j <;> norm_num [score, Prod.Lex.toLex_le_toLex, utility, quantity, price]

example : select (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 0) (fun _ ↦ 0) =
    1 := by
  rw [select_eq_iff]
  refine ⟨Finset.mem_univ _, fun j _ ↦ ?_⟩
  fin_cases j <;> norm_num [score, Prod.Lex.toLex_le_toLex]

example : (direct Finset.univ Finset.univ_nonempty quantity price (fun v q : ℝ ↦ v * q)
    (fun _ ↦ (4 : ℝ))).2 () = 3 := by
  change price (select Finset.univ Finset.univ_nonempty (utility 4) price) = 3
  rw [selected_four]
  norm_num [price]

-- When the winning label is outside the offered set, it cannot be selected.
example : select ({0, 1} : Finset (Fin 3)) (by decide) (utility 4) price = 1 := by
  rw [select_eq_iff]
  refine ⟨by decide, fun j hj ↦ ?_⟩
  fin_cases j <;> norm_num [score, Prod.Lex.toLex_le_toLex, utility, quantity, price] at *

-- The utility-maximizing tie selects payment, even when the cheaper entry has the larger label.
example : select (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 0)
    (fun j ↦ if j = 0 then 3 else 1) = 0 := by
  rw [select_eq_iff]
  refine ⟨Finset.mem_univ _, fun j _ ↦ ?_⟩
  fin_cases j <;> norm_num [score, Prod.Lex.toLex_le_toLex]

-- With only the two paid labels offered, the lottery guarantees nonnegative utility to value 3.
-- There is no zero-price outside option in this menu.
example : 0 ≤ MathlibExt.GameTheory.MechanismDesign.Taxation.quasilinearUtility
    (fun _ : Unit ↦ fun v q : ℝ ↦ v * q) () 3
    (direct ({1, 2} : Finset (Fin 3)) (by decide) quantity price (fun v q : ℝ ↦ v * q)
      (fun _ ↦ 3)) := by
  apply direct_utility_nonneg (out := (1 : Fin 3))
  · decide
  · norm_num [quantity, price]

end

end MathlibExtTest.GameTheory.MechanismDesign.FiniteMenuChoice
