/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EliminationOrderings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for burden and cost comparisons

These examples exercise burden formulas with nonzero control burdens, equal and unequal
positive durations, strict and weak comparisons, ties and a reversed preference. Three
areas test existence and optimality of a decreasing-burden order. Cost examples cover the
exact linear model with both duration cases, saturated reversal and the prevalence discrepancy.

Source: N. Chitnis, A. Schapira, C. Schindler, M. A. Penny and T. A. Smith, *Mathematical
analysis to prioritise strategies for malaria elimination*, Journal of Theoretical Biology
455 (2018), Sections 3.1–3.2, Eqs. (9)–(11), (15), (18)–(20), Tables 2–3 and Appendices B–G,
https://doi.org/10.1016/j.jtbi.2018.07.007.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.EliminationOrderings

open Domains.Biology.Epidemiology.EliminationOrdering
open Domains.Biology.Epidemiology.EliminationOrderings

example : burdenA 7 2 (-1) 3 3 2 = 9 ∧ burdenB 7 2 (-1) 3 3 2 = 17 ∧
    burdenB 7 2 (-1) 3 3 2 - burdenA 7 2 (-1) 3 3 2 = 8 := by
  obtain ⟨hA, hB, hD, _, _⟩ :=
    burden_and_cost_comparison_of_elimination_orderings.1
      7 2 (-1) 3 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hA hB hD
  exact ⟨hA, hB, hD⟩

example : burdenA 7 2 1 3 2 2 < burdenB 7 2 1 3 2 2 :=
  (burden_and_cost_comparison_of_elimination_orderings.1
    7 2 1 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 rfl

example : burdenA 7 2 1 3 3 2 < burdenB 7 2 1 3 3 2 ∧
    burdenA 7 2 1 3 3 2 ≤ burdenB 7 2 1 3 3 2 := by
  have h := (burden_and_cost_comparison_of_elimination_orderings.1
    7 2 1 3 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
      (by norm_num)
  exact ⟨h.1.mpr (by norm_num), h.2.2.mpr (by norm_num)⟩

example : burdenA 6 2 1 3 3 1 = burdenB 6 2 1 3 3 1 ∧
    burdenA 6 2 1 3 3 1 ≤ burdenB 6 2 1 3 3 1 ∧
    ¬ burdenA 6 2 1 3 3 1 < burdenB 6 2 1 3 3 1 := by
  have h := (burden_and_cost_comparison_of_elimination_orderings.1
    6 2 1 3 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
      (by norm_num)
  refine ⟨h.2.1 (by norm_num), h.2.2.mpr (by norm_num), ?_⟩
  intro hab
  have hratio := h.1.mp hab
  norm_num at hratio

example : burdenB 3 2 1 3 5 1 < burdenA 3 2 1 3 5 1 := by
  have h := (burden_and_cost_comparison_of_elimination_orderings.1
    3 2 1 3 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
      (by norm_num)
  apply lt_of_not_ge
  intro hab
  have hratio := h.2.2.mp hab
  norm_num at hratio

example : ∃ σ : Equiv.Perm (Fin 3), Antitone (![(2 : ℝ), 5, 9] ∘ σ) ∧
    ∀ τ : Equiv.Perm (Fin 3),
      orderBurden ![2, 5, 9] ![1, 3, 4] (fun _ => 2) σ ≤
        orderBurden ![2, 5, 9] ![1, 3, 4] (fun _ => 2) τ := by
  have h := burden_and_cost_comparison_of_elimination_orderings.2.1
    3 ![2, 5, 9] ![1, 3, 4] 2 (by norm_num)
  obtain ⟨σ, hσ⟩ := h.1
  exact ⟨σ, hσ, h.2 σ hσ⟩

example (τ : Equiv.Perm (Fin 3)) :
    orderBurden ![2, 5, 9] ![1, 3, 4] (fun _ => 2) (Equiv.swap 0 2) ≤
      orderBurden ![2, 5, 9] ![1, 3, 4] (fun _ => 2) τ := by
  have hσ : Antitone (![(2 : ℝ), 5, 9] ∘ Equiv.swap 0 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def] at *
  exact (burden_and_cost_comparison_of_elimination_orderings.2.1
    3 ![2, 5, 9] ![1, 3, 4] 2 (by norm_num)).2 _ hσ τ

example : costDifference 1 2 3 2 5 7 11 13 = 70 := by
  have h := (burden_and_cost_comparison_of_elimination_orderings.2.2.1
    1 2 3 2 5 7 11 13).1
  norm_num at h
  exact h

example : costDifference 1 2 3 2 (linearVulnerability 2 2)
    (linearVulnerability 2 3) 3 3 = -18 ∧
    costDifference 1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 3 3 < 0 := by
  have h := ((burden_and_cost_comparison_of_elimination_orderings.2.2.1
    1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 3 3).2.1
      2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl).1 rfl
  norm_num at h
  exact h

example : costDifference 1 2 3 2 (linearVulnerability 2 2)
    (linearVulnerability 2 3) 5 3 < 0 :=
  ((burden_and_cost_comparison_of_elimination_orderings.2.2.1
    1 2 3 2 (linearVulnerability 2 2) (linearVulnerability 2 3) 5 3).2.1
      2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl).2 (by norm_num)

example : costDifference 1 2 3 2 2 2 3 3 = 12 ∧
    0 < costDifference 1 2 3 2 2 2 3 3 := by
  have h := (burden_and_cost_comparison_of_elimination_orderings.2.2.1
    1 2 3 2 2 2 3 3).2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl rfl
  norm_num at h
  exact h

example : costDifference 1 1 (6 / 5) (11 / 10) (prevalence (11 / 10))
    (prevalence (6 / 5)) 1 1 ≠ 1 * 1 * (1 + 1) * (11 / 10 - 6 / 5) := by
  obtain ⟨hprevalence, hlinear⟩ :=
    burden_and_cost_comparison_of_elimination_orderings.2.2.2.1
  rw [hprevalence, hlinear]
  norm_num

example (b₁ b₂ : ℝ) : burdenA 2 1 b₁ b₂ 2 1 = burdenB 2 1 b₁ b₂ 2 1 :=
  burden_and_cost_comparison_of_elimination_orderings.2.2.2.2 b₁ b₂

end DomainsTest.Biology.Epidemiology.EliminationOrderings
