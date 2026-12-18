/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleExactCoefficient
public import MathlibExt.Algebra.Homology.CommutingDoubleModuleModels
public import MathlibExt.Algebra.Homology.OperatorDiagramKernelElementCharts

/-!
# Original double-kernel and joint-cokernel elements in module diagrams

Native evaluation preserves the two actual finite kernel/cokernel diagrams.
The exact coefficient comparisons and original module charts therefore
identify the actual pointwise common-kernel elements and joint-coinvariant
classes. This extends the published single-operator element charts without
an assumed product-exactness or pointwise comparison Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace CategoryTheory.Limits.CommutingOperators

variable {R : Type uR} [Ring R] {J : Type uJ} [Category.{vJ} J]
  (F : J ⥤ ModuleCat.{vM} R) (b c : F ⟶ F) (h : b ≫ c = c ≫ b)

/-- The actual diagram double kernel has the original pointwise common-kernel chart. -/
def doubleKernelElementChart (j : J) :
    (doubleKernel b c h).obj j ≅
      ModuleCat.of R ((b.app j).hom.ker ⊓ (c.app j).hom.ker) :=
  doubleKernelCoefficientIso ((evaluation J (ModuleCat.{vM} R)).obj j) b c h ≪≫
    moduleDoubleKernelIso (F.obj j) (b.app j) (c.app j) (NatTrans.congr_app h j)

/-- The pointwise common-kernel chart retains the original total diagram inclusion. -/
@[reassoc (attr := simp)]
theorem doubleKernelElementChart_hom_subtype (j : J) :
    (doubleKernelElementChart F b c h j).hom ≫
        commonKernelSubtype (F.obj j) (b.app j) (c.app j) =
      (doubleKernelι b c h).app j := by
  simp only [doubleKernelElementChart, Iso.trans_hom, Category.assoc,
    moduleDoubleKernelIso_hom_subtype]
  exact doubleKernelComparison_ι ((evaluation J (ModuleCat.{vM} R)).obj j) b c h

/-- The actual diagram double cokernel has the original pointwise joint-coinvariant chart. -/
def doubleCokernelElementChart (j : J) :
    (doubleCokernel b c h).obj j ≅
      ModuleCat.of R (F.obj j ⧸ ((b.app j).hom.range ⊔ (c.app j).hom.range)) :=
  (doubleCokernelCoefficientIso ((evaluation J (ModuleCat.{vM} R)).obj j) b c h).symm ≪≫
    moduleDoubleCokernelIso (F.obj j) (b.app j) (c.app j) (NatTrans.congr_app h j)

/-- The pointwise joint-coinvariant chart retains the original total diagram projection. -/
@[reassoc (attr := simp)]
theorem doubleCokernelElementChart_π_hom (j : J) :
    (doubleCokernelπ b c h).app j ≫ (doubleCokernelElementChart F b c h j).hom =
      jointRangeProjection (F.obj j) (b.app j) (c.app j) := by
  let E := (evaluation J (ModuleCat.{vM} R)).obj j
  let e := doubleCokernelCoefficientIso E b c h
  have he : doubleCokernelπ (b.app j) (c.app j) (NatTrans.congr_app h j) ≫ e.hom =
      (doubleCokernelπ b c h).app j := doubleCokernelπ_comparison E b c h
  have hi : (doubleCokernelπ b c h).app j ≫ e.inv =
      doubleCokernelπ (b.app j) (c.app j) (NatTrans.congr_app h j) := by
    rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (doubleCokernelπ b c h).app j ≫
      (e.inv ≫ (moduleDoubleCokernelIso (F.obj j) (b.app j) (c.app j)
        (NatTrans.congr_app h j)).hom) = _
  rw [← Category.assoc, hi, moduleDoubleCokernelIso_π_hom]

end CategoryTheory.Limits.CommutingOperators
