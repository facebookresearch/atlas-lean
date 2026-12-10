/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.StrictVectorChromaticNumber

import Mathlib.Tactic.FinCases

/-!
# Tests for strict vector chromatic number and the Lovász theta function

`SimpleGraph.strictVectorChromaticNumber_eq_lovaszTheta_compl` gives strict vector chromatic
number three for the complete graph on three vertices and two for the three-vertex path
`MathlibExtTest.GraphTheory.StrictVectorChromaticNumber.pathThree`.
-/

@[expose] public section

namespace MathlibExtTest.GraphTheory.StrictVectorChromaticNumber

open MathlibExt.Combinatorics.SimpleGraph.LovaszTheta

example : (⊤ : SimpleGraph (Fin 3)).strictVectorChromaticNumber = 3 := by
  rw [SimpleGraph.strictVectorChromaticNumber_eq_lovaszTheta_compl _
    ⟨0, 1, by decide⟩, compl_top]
  apply le_antisymm
  · have hcol : (⊥ : SimpleGraph (Fin 3))ᶜ.Colorable 3 := by
      simpa using (⊤ : SimpleGraph (Fin 3)).colorable_of_fintype
    exact_mod_cast lovaszTheta_le_of_colorable hcol
  · have h := indepNum_le_lovaszTheta (⊥ : SimpleGraph (Fin 3))
    have hα : (⊥ : SimpleGraph (Fin 3)).indepNum = 3 := by
      rw [← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top]
      simp
    rw [hα] at h
    exact_mod_cast h

private def pathThree : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j => i.val + 1 = j.val

example : pathThree.strictVectorChromaticNumber = 2 := by
  have hE : ∃ i j, pathThree.Adj i j :=
    ⟨0, 1, by norm_num [pathThree, SimpleGraph.fromRel_adj]⟩
  rw [SimpleGraph.strictVectorChromaticNumber_eq_lovaszTheta_compl _ hE]
  apply le_antisymm
  · have hcol : pathThree.Colorable 2 := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => if v = 1 then (1 : Fin 2) else 0) ?_⟩
      intro v w h
      fin_cases v <;> fin_cases w <;> simp_all [pathThree, SimpleGraph.fromRel_adj]
    have hcol' : pathThreeᶜᶜ.Colorable 2 := by simpa using hcol
    exact_mod_cast lovaszTheta_le_of_colorable hcol'
  · have hs : pathThreeᶜ.IsIndepSet (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      intro v hv w hw hvw
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
        simp_all [pathThree, SimpleGraph.fromRel_adj, SimpleGraph.compl_adj]
    have hα : (2 : ℝ) ≤ pathThreeᶜ.indepNum := by
      have h := hs.card_le_indepNum
      have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      rw [hc] at h
      exact_mod_cast h
    exact hα.trans (indepNum_le_lovaszTheta pathThreeᶜ)

end MathlibExtTest.GraphTheory.StrictVectorChromaticNumber
