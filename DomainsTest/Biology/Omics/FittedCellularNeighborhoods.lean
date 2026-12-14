/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.FittedCellularNeighborhoods

/-!
# Checks for the fitted cellular-neighbourhood workflow
-/

namespace DomainsTest.Biology.Omics.FittedCellularNeighborhoods

open Finset Domains.Biology.Omics.CellularNeighborhoods

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def positions : Fin 10 → Plane := fun _ => 0

private def oneRegion : Fin 10 → Unit := fun _ => ()

private def fullWindows : Fin 10 → Finset (Fin 10) := fun _ => univ

private def validWindows :
    {W : Fin 10 → Finset (Fin 10) // IsTenCellRegionalWindowFamily positions oneRegion W} :=
  ⟨fullWindows, by constructor <;> simp [fullWindows, oneRegion]⟩

-- Coincident positions do not permit windows to borrow cells from a different region.
example : ¬ IsTenCellRegionalWindowFamily positions (id : Fin 10 → Fin 10) fullWindows := by
  intro h
  exact (by decide : (1 : Fin 10) ≠ 0) (h.same_region 0 1 (mem_univ 1))

private noncomputable def checkFrequencies (f : Fin 10 → EuclideanSpace ℝ (Fin 29))
    (_ : Fin 10) : Fin 10 := by
  classical
  exact if f 0 28 = 1 then 3 else 4

-- Ten occurrences of raw type 28 give frequency one, not a count of ten. The raw type does not
-- remove the cell; the designated fitted cluster does.
example : fittedNeighborhoodLabels (fun _ => 28) validWindows checkFrequencies 4 0 = some 3 := by
  norm_num [fittedNeighborhoodLabels, checkFrequencies, validWindows, fullWindows,
    Function.comp_apply, composition]

example : fittedNeighborhoodLabels (fun _ => 28) validWindows checkFrequencies 3 0 = none := by
  norm_num [fittedNeighborhoodLabels, checkFrequencies, validWindows, fullWindows,
    Function.comp_apply, composition]

-- Each cell takes the fit's label at its own row, not that of an adjacent row.
example : fittedNeighborhoodLabels (fun _ => 0) validWindows (fun _ i => i) 0 1 = some 1 :=
  rfl

end DomainsTest.Biology.Omics.FittedCellularNeighborhoods
