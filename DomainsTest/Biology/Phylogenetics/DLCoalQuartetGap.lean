/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.DLCoalQuartetGap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Boundary checks for quartet geometry and the birth–death marginals -/

open Biology.Phylogenetics.DLCoal

-- In a caterpillar the ancestor used for the sharing count is not the quartet root.
example : ancestor (ancestor [false, false, false] [false, false, true]) [false, true] = [false] ∧
    ancestor [false] [true] = [] := by decide

-- On the *same* caterpillar, the matching split is accepted and a discordant one rejected.
example : displaysABCD ![[false, false, false], [false, false, true], [false, true], [true]] = true ∧
    displaysABCD ![[false, false, false], [false, true], [false, false, true], [true]] = false := by
  decide

-- The resolved split persists if the outgroup is relabeled A instead of D.
example : displaysABCD ![[true], [false, true], [false, false, false], [false, false, true]] = true :=
  by decide

-- An extinct child supplied no tip, but its parent copy crossed the species vertex.
example : copiesAt [] [] (.fork 1 (some []) .lost .lost) = [[]] ∧
    copiesAt [false] [] (.fork 1 (some []) .lost .lost) = [] := by decide

-- Each daughter surviving a duplication is a distinct locus copy at the same species.
example : copiesAt [true] [] (.fork 1 none (.tip [true]) (.tip [true])) = [[false], [true]] := by
  decide

-- With two equally represented loci, the fixed-count collision bound is attained.
example : (∑ j : Fin 2, ((![2, 2] j : ℕ) : ℝ) ^ 2) / (∑ j : Fin 2, ((![2, 2] j : ℕ) : ℝ)) ^ 2 =
    1 / 2 := by norm_num [Fin.sum_univ_two]

-- A locus with no descendants does not count towards the sampling weights.
example : (∑ j : Fin 2, ((![0, 3] j : ℕ) : ℝ) ^ 2) / (∑ j : Fin 2, ((![0, 3] j : ℕ) : ℝ)) ^ 2 =
    1 := by norm_num [Fin.sum_univ_two]

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped ENNReal

-- With no duplication, a terminal branch survives exactly when its loss clock has not rung.
example (m : Model) (t : ℝ) (p : List Bool) (k : ℕ) (h : m.birth = 0) :
    forward m (k + 1) (.leaf ()) p t (fun | .tip _ => 1 | _ => 0) =
      ENNReal.ofReal (Real.exp (-(m.loss : ℝ) * t)) := by
  simp [forward, h]

-- Two lineages arriving from tips must merge on a daughter edge. Keeping all histories
-- would give weight one instead of the Kingman two-to-one transition.
example (chosen : Fin 4 → List Bool) (t : ℝ) :
    coal chosen [] true (.fork t (some []) (.tip [false]) (.tip [true])) (fun _ _ => 1) =
      1 - Real.exp (-t) := by
  have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp [coal, branchStep, h, tavareProb_two_one]

example (m : Model) (h : m.birth = m.loss) : m.maxExpectedCopies ≤ 1 := by
  simpa [h] using maxExpectedCopies_le m
