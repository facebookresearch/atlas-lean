/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.ReactionQuotient
import Mathlib.Tactic.FinCases

/-!
# Reaction quotient specification tests

Three species exercise reactant, product, and nonparticipant activities, real scaling,
charge conservation with common and distinct phase potentials, standard-state changes,
and nonzero-charge ion transfer. A four-species case separates participating neutral species
from nonparticipating charged species in the common-potential condition.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition,
§11.8.1, Eqs. (11.8.3)–(11.8.11), for the quotient, its logarithm, the equilibrium condition
and the exponential formula for the constant; the source does not state the scaling,
change-of-standard-state and potential-difference clauses, which are stated here without a
source:
https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant
-/

public section

namespace DomainsTest.Chemistry.ReactionQuotient

open WantedExt.Chemistry
open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

private def stoichiometry : Fin 3 → ℝ := ![-1, 1, 0]
private def standard : Fin 3 → ℝ := ![2, 5, 7]
private def charge : Fin 3 → ℤ := ![1, 1, 0]
private def activities : Fin 3 → ℝ := ![2, 8, 5]
private def potentials : Fin 3 → ℝ := ![6, 6, 9]
private def commonPhase : Fin 3 → ℝ := ![2, 2, 11]
private def distinctPhases : Fin 3 → ℝ := ![1, 3, 11]
private def changedStandard : Fin 3 → ℝ := ![3, 7, 10]

local notation "specification" =>
  reactionQuotient_spec stoichiometry standard charge 2 3 4 (by norm_num) (by norm_num)
    (by norm_num)

private theorem activities_pos : ∀ i, 0 < activities i := by
  intro i
  fin_cases i <;> norm_num [activities]

/-- Positive activities give a positive quotient for a three-species reaction. -/
theorem quotient_positive : 0 < reactionQuotient (![-1, 1, 0] : Fin 3 → ℝ) ![2, 8, 5] := by
  simpa only [stoichiometry, activities] using (specification.1 activities activities_pos).1

example : Real.log (reactionQuotient stoichiometry activities) =
    -Real.log 2 + Real.log 8 := by
  simpa [stoichiometry, activities, Fin.sum_univ_succ] using
    (specification.1 activities activities_pos).2.1

example : reactionQuotient stoichiometry ![4, 16, 6] =
    reactionQuotient stoichiometry activities ↔
    -Real.log 4 + Real.log 16 = -Real.log 2 + Real.log 8 := by
  simpa [stoichiometry, activities, Fin.sum_univ_succ] using
    (specification.1 activities activities_pos).2.2.1 ![4, 16, 6]
      (by intro i; fin_cases i <;> norm_num)

example : reactionQuotient stoichiometry ![2, 9, 5] ≠
    reactionQuotient stoichiometry activities := by
  norm_num [reactionQuotient, stoichiometry, activities, Fin.prod_univ_succ,
    Real.rpow_neg_one]

example : reactionQuotient stoichiometry ![2, 8, 0] =
    reactionQuotient stoichiometry activities := by
  apply (specification.1 activities activities_pos).2.2.2.1
  intro i hi
  fin_cases i <;> norm_num [stoichiometry, activities] at *

example : reactionQuotient stoichiometry ![2, 8, -5] =
    reactionQuotient stoichiometry activities := by
  apply (specification.1 activities activities_pos).2.2.2.1
  intro i hi
  fin_cases i <;> norm_num [stoichiometry, activities] at *

example : reactionQuotient (fun i ↦ (3 / 2 : ℝ) * stoichiometry i) activities =
    reactionQuotient stoichiometry activities ^ (3 / 2 : ℝ) :=
  (specification.1 activities activities_pos).2.2.2.2 (3 / 2) (by norm_num)

private theorem reaction_equilibrium : IsReactionEquilibrium stoichiometry potentials := by
  norm_num [IsReactionEquilibrium, stoichiometry, potentials, Fin.sum_univ_succ]

example : reactionQuotient stoichiometry
    (fun i ↦ relativeActivity (potentials i) (standard i) 2 3 4 (charge i)
      (distinctPhases i)) = thermodynamicEquilibriumConstant stoichiometry standard 2 3 *
        Real.exp (-(4 / 3 : ℝ)) := by
  convert (specification.2.1 potentials distinctPhases reaction_equilibrium).1 using 1
  norm_num [stoichiometry, charge, distinctPhases, Fin.sum_univ_succ]

example : thermodynamicEquilibriumConstant stoichiometry standard 2 3 =
    reactionQuotient stoichiometry
      (fun i ↦ relativeActivity (potentials i) (standard i) 2 3 4 (charge i)
        (commonPhase i)) := by
  apply (specification.2.1 potentials commonPhase reaction_equilibrium).2
  · norm_num [stoichiometry, charge, Fin.sum_univ_succ]
  · refine ⟨2, ?_⟩
    intro i hν hz
    fin_cases i <;> norm_num [stoichiometry, charge, commonPhase] at *

example : thermodynamicEquilibriumConstant
    (fun i ↦ (3 / 2 : ℝ) * stoichiometry i) standard 2 3 =
      thermodynamicEquilibriumConstant stoichiometry standard 2 3 ^ (3 / 2 : ℝ) :=
  specification.2.2.1 (3 / 2) (by norm_num)

example : thermodynamicEquilibriumConstant stoichiometry changedStandard 2 3 =
    thermodynamicEquilibriumConstant stoichiometry standard 2 3 * Real.exp (-(1 / 6 : ℝ)) := by
  convert specification.2.2.2.1 changedStandard using 1
  norm_num [stoichiometry, standard, changedStandard, Fin.sum_univ_succ]

example : reactionQuotient stoichiometry
    (fun i ↦ relativeActivity (activities i) (changedStandard i) 2 3 4 (charge i)
      (distinctPhases i)) = reactionQuotient stoichiometry
        (fun i ↦ relativeActivity (activities i) (standard i) 2 3 4 (charge i)
          (distinctPhases i)) * Real.exp (-(1 / 6 : ℝ)) := by
  convert specification.2.2.2.2.1 activities distinctPhases changedStandard using 1
  norm_num [stoichiometry, standard, changedStandard, Fin.sum_univ_succ]

example : relativeActivity 6 2 2 3 4 1 3 / relativeActivity 6 2 2 3 4 1 1 =
    Real.exp (-(4 / 3 : ℝ)) := by
  convert (specification.2.2.2.2.2 1 (by norm_num) 6 2 1 3).1 using 1
  norm_num

example : Real.exp (-((1 : ℝ) * 4 * (3 - 1)) / (2 * 3)) ≠
    Real.exp (-((1 : ℝ) * 4 * (4 - 1)) / (2 * 3)) := by
  intro h
  have heq : (3 - 1 : ℝ) = 4 - 1 :=
    (specification.2.2.2.2.2 1 (by norm_num) 6 2 1 3).2
      (by simpa only [Int.cast_one] using h)
  norm_num at heq

example : thermodynamicEquilibriumConstant (![-2, 1, 1, 0] : Fin 4 → ℝ) ![2, 5, 7, 9] 2 3 =
    reactionQuotient (![-2, 1, 1, 0] : Fin 4 → ℝ)
      (fun i ↦ relativeActivity (![3, 4, 2, 8] i) (![2, 5, 7, 9] i) 2 3 4
        (![1, 2, 0, 3] i) (![2, 2, 5, 11] i)) := by
  have h := reactionQuotient_spec (![-2, 1, 1, 0] : Fin 4 → ℝ) ![2, 5, 7, 9]
    ![1, 2, 0, 3] 2 3 4 (by norm_num) (by norm_num) (by norm_num)
  have heq : IsReactionEquilibrium (![-2, 1, 1, 0] : Fin 4 → ℝ) ![3, 4, 2, 8] := by
    norm_num [IsReactionEquilibrium, Fin.sum_univ_succ]
  apply (h.2.1 ![3, 4, 2, 8] ![2, 2, 5, 11] heq).2
  · norm_num [Fin.sum_univ_succ]
  · refine ⟨2, ?_⟩
    intro i hν hz
    fin_cases i <;> norm_num at *

example : relativeActivity 6 2 2 3 4 (-2) 3 / relativeActivity 6 2 2 3 4 (-2) 1 =
    Real.exp (8 / 3 : ℝ) := by
  convert (specification.2.2.2.2.2 (-2) (by norm_num) 6 2 1 3).1 using 1
  norm_num

end DomainsTest.Chemistry.ReactionQuotient
