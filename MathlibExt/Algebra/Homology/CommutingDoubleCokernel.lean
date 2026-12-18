/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Actual double cokernels of two commuting operators

The second original operator descends to the native cokernel of the first.
Its actual cokernel has a total projection killed by both original operators.
This projection has the universal property for the two original equations;
no quotient-by-sum model or exactness of a coefficient functor is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]
  {X Y Z : C}

/-- The actual second cokernel of the native descended original operator. -/
abbrev doubleCokernel (b c : X ⟶ X) (h : b ≫ c = c ≫ b) : C :=
  cokernel (cokernel.map b b c c h)

/-- The total projection retains the two original native cokernel projections. -/
def doubleCokernelπ (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    X ⟶ doubleCokernel b c h :=
  cokernel.π b ≫ cokernel.π (cokernel.map b b c c h)

/-- The total projection is epic because both original native projections are epic. -/
instance doubleCokernelπ_epi (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    Epi (doubleCokernelπ b c h) := by
  dsimp only [doubleCokernelπ]
  infer_instance

/-- The first original operator is killed by the total double-cokernel projection. -/
@[reassoc (attr := simp)]
theorem first_comp_doubleCokernelπ (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    b ≫ doubleCokernelπ b c h = 0 := by
  simp only [doubleCokernelπ, ← Category.assoc, cokernel.condition, zero_comp]

/-- The actual descended-operator square kills the second original operator. -/
@[reassoc (attr := simp)]
theorem second_comp_doubleCokernelπ (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    c ≫ doubleCokernelπ b c h = 0 := by
  have hs : cokernel.π b ≫ cokernel.map b b c c h = c ≫ cokernel.π b := by
    simp only [cokernel.map, cokernel.π_desc]
  calc
    c ≫ doubleCokernelπ b c h = (c ≫ cokernel.π b) ≫
        cokernel.π (cokernel.map b b c c h) := (Category.assoc _ _ _).symm
    _ = (cokernel.π b ≫ cokernel.map b b c c h) ≫
        cokernel.π (cokernel.map b b c c h) := by rw [hs]
    _ = cokernel.π b ≫ (cokernel.map b b c c h ≫
        cokernel.π (cokernel.map b b c c h)) := Category.assoc _ _ _
    _ = 0 := by rw [cokernel.condition, comp_zero]

/-- Two actual original zero equations earn descent from the native double cokernel. -/
def doubleCokernelDesc (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : X ⟶ Y) (hb : b ≫ q = 0) (hc : c ≫ q = 0) :
    doubleCokernel b c h ⟶ Y := by
  have hk : cokernel.map b b c c h ≫ cokernel.desc b q hb = 0 := by
    apply (cancel_epi (cokernel.π b)).mp
    simp only [← Category.assoc, cokernel.map, cokernel.π_desc, comp_zero]
    rw [Category.assoc, cokernel.π_desc, hc]
  exact cokernel.desc (cokernel.map b b c c h) (cokernel.desc b q hb) hk

/-- The earned double-cokernel descent has exactly the original total-projection readout. -/
@[reassoc (attr := simp)]
theorem doubleCokernelπ_desc (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : X ⟶ Y) (hb : b ≫ q = 0) (hc : c ≫ q = 0) :
    doubleCokernelπ b c h ≫ doubleCokernelDesc b c h q hb hc = q := by
  simp only [doubleCokernelDesc, doubleCokernelπ, Category.assoc, cokernel.π_desc]

/-- The original total projection determines maps out of the actual double cokernel. -/
theorem doubleCokernel_hom_ext (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    {f g : doubleCokernel b c h ⟶ Y}
    (he : doubleCokernelπ b c h ≫ f = doubleCokernelπ b c h ≫ g) : f = g :=
  (cancel_epi (doubleCokernelπ b c h)).mp he

/-- Every map out of the actual double cokernel is its original universal descent. -/
theorem doubleCokernelDesc_unique (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : X ⟶ Y) (hb : b ≫ q = 0) (hc : c ≫ q = 0)
    (f : doubleCokernel b c h ⟶ Y) (hf : doubleCokernelπ b c h ≫ f = q) :
    f = doubleCokernelDesc b c h q hb hc := by
  apply doubleCokernel_hom_ext b c h
  rw [hf, doubleCokernelπ_desc]

/-- Universal double-cokernel descents retain original postcomposition. -/
theorem doubleCokernelDesc_postcomp (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : X ⟶ Y) (hb : b ≫ q = 0) (hc : c ≫ q = 0) (p : Y ⟶ Z) :
    doubleCokernelDesc b c h (q ≫ p)
        (by rw [← Category.assoc, hb, zero_comp])
        (by rw [← Category.assoc, hc, zero_comp]) =
      doubleCokernelDesc b c h q hb hc ≫ p := by
  apply doubleCokernel_hom_ext b c h
  rw [doubleCokernelπ_desc, ← Category.assoc, doubleCokernelπ_desc]

end CategoryTheory.Limits.CommutingOperators
