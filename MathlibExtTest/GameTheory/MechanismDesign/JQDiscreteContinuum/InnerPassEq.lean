/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq
import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma30
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for multi-buyer selection, inner-pass DIMINISH invariants, and Lemma 30

Verifies concrete applications of `exists_split_between`, `multiBuyer_selection` on a two-buyer
step-potential family, `virtualCDF_mem`, and standard axioms across `MultiBuyerSelection`,
`InnerPassEq`, and `Lemma30`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq

open Set
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

/-- Concrete split of `D = 3` between lower bounds `(0, 1)` and upper bounds `(2, 3)`. -/
private theorem split_two_buyers :
    ∃ d : Fin 2 → ℝ, (∀ i ∈ (Finset.univ : Finset (Fin 2)), ![0, 1] i ≤ d i ∧ d i ≤ ![2, 3] i) ∧
      ∑ i, d i = 3 :=
  exists_split_between Finset.univ (a := ![0, 1]) (b := ![2, 3]) (D := 3)
    (fun i _ => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two])

/-- Concrete two-buyer `multiBuyer_selection` with step potentials `Ψ 0 p = if p ≤ 2 then 2 else 0`
and `Ψ 1 p = if p ≤ 3 then 1 else 0`, target `D = 2`, on `[1, 3]`: selects `ub ∈ [1, 3]` and splits
`D = 2` between right and left limits at `ub`. -/
private theorem selection_two_buyers :
    let Ψ : Fin 2 → ℝ → ℝ := fun i p =>
      if i = 0 then (if p ≤ 2 then 2 else 0) else (if p ≤ 3 then 1 else 0)
    let ub := selectTotal Finset.univ Ψ 2 1 3
    1 ≤ ub ∧ ub ≤ 3 ∧ ∃ d : Fin 2 → ℝ, ∑ i, d i = 2 := by
  intro Ψ ub
  have hanti : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Antitone (Ψ i) := by
    intro i _ x y hxy
    fin_cases i
    · change (if y ≤ (2 : ℝ) then (2 : ℝ) else 0) ≤ if x ≤ 2 then 2 else 0
      split_ifs <;> linarith
    · change (if y ≤ (3 : ℝ) then (1 : ℝ) else 0) ≤ if x ≤ 3 then 1 else 0
      split_ifs <;> linarith
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ p, 3 < p → Ψ i p = 0 := by
    intro i _ p hp
    fin_cases i
    · change (if p ≤ (2 : ℝ) then (2 : ℝ) else 0) = 0
      exact ite_eq_right (by linarith)
    · change (if p ≤ (3 : ℝ) then (1 : ℝ) else 0) = 0
      exact ite_eq_right (by linarith)
  have hDv : (2 : ℝ) ≤ ∑ i : Fin 2, Ψ i 1 := by
    rw [Fin.sum_univ_two]; norm_num [Ψ]
  have h := multiBuyer_selection (Finset.univ : Finset (Fin 2)) hanti hzero (by norm_num)
    (by norm_num) hDv
  obtain ⟨h1, h2, -, -, -, -, d, -, hsum, -⟩ := h
  exact ⟨h1, h2, d, hsum⟩

private theorem virtualCDF_zero_mem (x : ℝ) :
    virtualCDF (fun _ : ℝ => (0 : ℝ)) x ∈ Icc (0 : ℝ) 1 :=
  ⟨virtualCDF_nonneg _ x, MeasureTheory.measureReal_le_one⟩

#print axioms exists_split_between
#print axioms multiBuyer_selection
#print axioms innerPass_le
#print axioms lemma30

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq
