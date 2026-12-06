/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.SelectedSecondHornPushout

/-!
# The two-step comparison for the selected horn attachments

The first characteristic edge is the middle component of the comparison.
The second pushout determines its final component on both legs.
-/

public section

noncomputable section
set_option autoImplicit false

open CategoryTheory FirstHornBatch SecondHornPushout SelectedSecondHornPushout
open scoped Simplicial

namespace SelectedSecondHornComparison

/-- The old vertex, the retained first edge, and its second attachment. -/
abbrev selectedSteps : ComposableArrows SSet.{0} 2 :=
  ComposableArrows.mk₂ q₀ selectedAdvance

private theorem selected_zero_one : selectedSteps.map' 0 1 = q₀ := by
  dsimp [selectedSteps]

private theorem selected_one_two : selectedSteps.map' 1 2 = selectedAdvance := by
  dsimp [selectedSteps]

private theorem firstSquare :
    selectedSteps.map' 0 1 ≫ cell 0 = (𝟙 (Δ[0] : SSet.{0})) ≫ twoSteps.map' 0 1 := by
  simpa only [selected_zero_one, twoSteps_maps.1, Category.id_comp] using includedEndpoint 0

private theorem secondSquare :
    selectedSteps.map' 1 2 ≫ selectionComparison = cell 0 ≫ twoSteps.map' 1 2 := by
  simpa only [selected_one_two, twoSteps_maps.2.1] using selectionComparison_legs.1

/-- Compare the selected diagram with the ambient diagram on the actual stage maps. -/
def selectionMap : selectedSteps ⟶ twoSteps :=
  ComposableArrows.homMk₂ (𝟙 (Δ[0] : SSet.{0})) (cell 0) selectionComparison
    firstSquare secondSquare

/-- The comparison fixes the root and uses the retained first edge and the chosen successor map. -/
theorem selectionMap_components :
    selectionMap.app 0 = 𝟙 (Δ[0] : SSet.{0}) ∧ selectionMap.app 1 = cell 0 ∧
      selectionMap.app 2 = selectionComparison := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [selectionMap, ComposableArrows.homMk₂_app_zero]
  · simp only [selectionMap, ComposableArrows.homMk₂_app_one]
  · simp only [selectionMap, ComposableArrows.homMk₂_app_two]

/-- Both consecutive transitions commute with the actual diagram comparison. -/
theorem selectionMap_consecutive :
    (selectedSteps.map' 0 1 ≫ selectionMap.app 1 =
      selectionMap.app 0 ≫ twoSteps.map' 0 1) ∧
    (selectedSteps.map' 1 2 ≫ selectionMap.app 2 =
      selectionMap.app 1 ≫ twoSteps.map' 1 2) := by
  exact ⟨by simpa only [selectionMap_components.1, selectionMap_components.2.1] using firstSquare,
    by simpa only [selectionMap_components.2.1, selectionMap_components.2.2] using secondSquare⟩

/-- The characteristic edge is preserved by the very same final component. -/
theorem selectionMap_lateCell : selectedLateCell ≫ selectionMap.app 2 = lateCell := by
  simpa only [selectionMap_components.2.2] using selectionComparison_legs.2

/-- The transported map from the first to the last vertex is the actual ambient composite. -/
theorem selectionMap_zero_two : selectedSteps.map' 0 2 ≫ selectionMap.app 2 = x ≫ advance := by
  calc
    selectedSteps.map' 0 2 ≫ selectionMap.app 2 =
        selectedSteps.map' 0 1 ≫ (selectedSteps.map' 1 2 ≫ selectionMap.app 2) := by
      rw [selectedSteps.map'_comp 0 1 2, Category.assoc]
    _ = (selectionMap.app 0 ≫ twoSteps.map' 0 1) ≫ twoSteps.map' 1 2 := by
      rw [selectionMap_consecutive.2, ← Category.assoc, selectionMap_consecutive.1]
    _ = x ≫ advance := by
      rw [selectionMap_components.1, twoSteps_maps.1, twoSteps_maps.2.1]
      exact congrArg (fun leg : (Δ[0] : SSet.{0}) ⟶ X₁ => leg ≫ advance) (Category.id_comp x)

end SelectedSecondHornComparison
