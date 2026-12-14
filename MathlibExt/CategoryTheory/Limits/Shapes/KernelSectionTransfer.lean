/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Original kernel transfer through an actual section

For two maps with common source and target, a section of the second map
projects the first native kernel into the second. The actual inclusion is
the original first inclusion minus its second-map/section correction.

Every additive functor preserves this characteristic through its original
native kernel comparisons. No equality of the two maps is required here;
homotopy supplies the homology comparison in the complex application.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {X Y : C} (f g : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ g = 𝟙 Y)

/-- The original first kernel is sent to the second by the actual
section projection, using the native kernel lift. -/
def kernelSectionTransfer : kernel f ⟶ kernel g :=
  kernel.lift g (kernel.ι f - kernel.ι f ≫ g ≫ s) (by
    simp only [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id, sub_self])

/-- The characteristic retains the original inclusion and correction. -/
@[reassoc]
theorem kernelSectionTransfer_ι :
    kernelSectionTransfer f g s hs ≫ kernel.ι g =
      kernel.ι f - kernel.ι f ≫ g ≫ s :=
  kernel.lift_ι _ _ _

/-- Transferring a kernel to itself is the identity for every actual section. -/
theorem kernelSectionTransfer_self : kernelSectionTransfer g g s hs = 𝟙 (kernel g) := by
  apply (cancel_mono (kernel.ι g)).1
  rw [kernelSectionTransfer_ι, Category.id_comp, kernel.condition_assoc,
    zero_comp, sub_zero]

variable {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- Additive functor transport retains the same original section transfer
through the actual native comparison of each coefficient kernel. -/
theorem kernelSectionTransfer_functor :
    F.map (kernelSectionTransfer f g s hs) ≫ kernelComparison g F =
      kernelComparison f F ≫ kernelSectionTransfer (F.map f) (F.map g) (F.map s)
        (by rw [← F.map_comp, hs, F.map_id]) := by
  apply (cancel_mono (kernel.ι (F.map g))).1
  calc
    (F.map (kernelSectionTransfer f g s hs) ≫ kernelComparison g F) ≫
        kernel.ι (F.map g) = F.map (kernel.ι f - kernel.ι f ≫ g ≫ s) := by
      rw [Category.assoc, kernelComparison_comp_ι, ← F.map_comp, kernelSectionTransfer_ι]
    _ = kernelComparison f F ≫
        (kernel.ι (F.map f) - kernel.ι (F.map f) ≫ F.map g ≫ F.map s) := by
      simp only [Functor.map_sub, Functor.map_comp, Preadditive.comp_sub,
        Category.assoc, kernelComparison_comp_ι, kernelComparison_comp_ι_assoc]
    _ = (kernelComparison f F ≫ kernelSectionTransfer (F.map f) (F.map g) (F.map s)
        (by rw [← F.map_comp, hs, F.map_id])) ≫ kernel.ι (F.map g) := by
      rw [Category.assoc, kernelSectionTransfer_ι]

variable (G : C ⥤ D) [G.Additive]

/-- A natural transformation of additive functors preserves the same
section projection through the actual native maps of both image kernels. -/
theorem kernelSectionTransfer_natTrans (α : F ⟶ G) :
    kernelSectionTransfer (F.map f) (F.map g) (F.map s)
        (by rw [← F.map_comp, hs, F.map_id]) ≫
        kernel.map (F.map g) (G.map g) (α.app X) (α.app Y) (α.naturality g) =
      kernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) ≫
        kernelSectionTransfer (G.map f) (G.map g) (G.map s)
          (by rw [← G.map_comp, hs, G.map_id]) := by
  have hc : kernel.ι (F.map f) ≫ F.map g ≫ F.map s ≫ α.app X =
      kernel.ι (F.map f) ≫ α.app X ≫ G.map g ≫ G.map s := by
    calc
      kernel.ι (F.map f) ≫ F.map g ≫ F.map s ≫ α.app X =
          kernel.ι (F.map f) ≫ F.map g ≫ α.app Y ≫ G.map s := by
        rw [α.naturality s]
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun a => kernel.ι (F.map f) ≫ a ≫ G.map s) (α.naturality g)
  apply (cancel_mono (kernel.ι (G.map g))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    kernelSectionTransfer_ι, kernelSectionTransfer_ι_assoc,
    Preadditive.sub_comp, Preadditive.comp_sub]
  exact congrArg (fun a => kernel.ι (F.map f) ≫ α.app X - a) hc

end CategoryTheory.Limits
