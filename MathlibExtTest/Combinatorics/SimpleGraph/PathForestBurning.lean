/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PathForestBurning
import Mathlib.Data.Fin.VecNotation

open SimpleGraph SimpleGraph.PathBurning Finset

-- Three legal sources on the nine-vertex path. The oldest source gets radius two.
private abbrev P := pathGraph 9
private def exactHistory : List (Fin 9) := [8, 6, 2]
example : simulate P exactHistory = univ := by decide +kernel
example : Legal P exactHistory := by
  simp only [exactHistory, Legal, ← mem_simulate]; decide +kernel
example : ¬Legal P [2, 2] := by simp only [Legal, ← mem_simulate]; decide +kernel
example : ¬BurnableIn P 2 ∧ BurnableIn P 3 := by
  rw [path_iff 9 2 (by decide), path_iff 9 3 (by decide)]; decide

-- For three components total capacity alone is insufficient, even if no order is two.
private def yes : Fin 3 → ℕ := ![3, 6, 7]
private def no : Fin 3 → ℕ := ![4, 6, 6]
private def slack : Fin 3 → ℕ := ![4, 5, 6]
example : check 4 yes = true ∧ check 4 no = false ∧ check 4 slack = true := by decide +kernel
example : (∃ l, Legal (forest yes) l ∧ l.length ≤ 4 ∧ burned (forest yes) l = Set.univ) ∧
    ¬BurnableIn (forest no) 4 := by
  constructor
  · have : Nonempty (Σ i, Fin (yes i)) := ⟨⟨0, ⟨0, by decide⟩⟩⟩
    apply (legal_iff _ _).mp
    exact (check_spec yes (by decide +kernel) 4).mp (by decide +kernel)
  · rw [← check_spec no (by decide +kernel)]; decide +kernel

-- Same total order, different minimum: (2, 14) is the exceptional pair, (3, 13) is not.
example : IsLeast {k | BurnableIn (forest (fun i : Bool => if i then 2 else 14)) k} 5 := by
  convert least_two_paths 2 14 (by decide) (by decide) using 1; decide +kernel
example : IsLeast {k | BurnableIn (forest (fun i : Bool => if i then 3 else 13)) k} 4 := by
  convert least_two_paths 3 13 (by decide) (by decide) using 1; decide +kernel
example : BurnableIn (forest (fun i : Bool => if i then 2 else 13)) 4 := by
  rw [two_paths 2 13 4 (by decide) (by decide) (by decide)]; decide

-- The general-radius statement permits equal radii and clipped intervals.
example : Coverable (forest (fun i : Bool => if i then 6 else 3)) (fun _ : Fin 3 => 1) := by
  apply (coverable_iff _ (by decide +kernel) _).mpr
  exact ⟨![true, true, false], by decide +kernel⟩

-- No rounds on a nonempty forest do not cover it.
example : ¬BurnableIn (forest (fun _ : Unit => 1)) 0 := by
  rw [← check_spec _ (by decide : ∀ _ : Unit, 0 < 1)]; decide
