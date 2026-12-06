/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.SecondHornPushout

/-!
# The second horn attachment after retaining the first occurrence

The characteristic edge of occurrence zero carries the smaller attaching map
into the original old stage. The induced comparison preserves the old-stage
leg and the characteristic edge of the second pushout.
-/

public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits FirstHornBatch SecondHornPushout
open scoped Simplicial

namespace SelectedSecondHornPushout

/-- The collapse of the literal horn to a vertex. -/
def hornToVertex : Horn ⟶ Δ[0] :=
  hornInclusion ≫ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : Δ[1] ⟶ Δ[0])

/-- The selected attaching map reads back at the original old stage, not the successor. -/
theorem attachingMap_comparison : (hornToVertex ≫ q₁) ≫ cell 0 = attachAtY := by
  calc
    (hornToVertex ≫ q₁) ≫ cell 0 = hornToVertex ≫ y := by
      rw [Category.assoc, cell_zero_endpoint]
    _ = attachAtY := by
      simpa only [hornToVertex, Category.assoc] using attachAtY_eq.symm

/-- The selected second pushout attaches at the end of the retained first edge. -/
abbrev SelectedX₂ := pushout (hornToVertex ≫ q₁) hornInclusion

/-- The old-stage leg of the selected second pushout. -/
def selectedAdvance : Δ[1] ⟶ SelectedX₂ :=
  pushout.inl (hornToVertex ≫ q₁) hornInclusion

/-- The characteristic edge of the selected second pushout. -/
def selectedLateCell : Δ[1] ⟶ SelectedX₂ :=
  pushout.inr (hornToVertex ≫ q₁) hornInclusion

private theorem comparison_condition :
    (hornToVertex ≫ q₁) ≫ (cell 0 ≫ advance) = hornInclusion ≫ lateCell := by
  rw [← Category.assoc, attachingMap_comparison, attachAtY_pushout]

/-- The successor comparison induced by the exact old-stage and cell maps. -/
def selectionComparison : SelectedX₂ ⟶ X₂ :=
  pushout.desc (cell 0 ≫ advance) lateCell comparison_condition

/-- The successor comparison retains both actual pushout legs. -/
theorem selectionComparison_legs :
    selectedAdvance ≫ selectionComparison = cell 0 ≫ advance ∧
      selectedLateCell ≫ selectionComparison = lateCell :=
  ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

end SelectedSecondHornPushout
