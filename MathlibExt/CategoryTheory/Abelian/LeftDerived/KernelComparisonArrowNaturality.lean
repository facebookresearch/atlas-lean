/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonObstruction

/-!
# Composition of the original derived kernel-comparison maps

The original obstruction map respects identities and composition of maps
of epimorphisms. The native cokernel maps of the preceding first-derived
arrows have the same laws. The canonical cokernel/obstruction isomorphism
intertwines these actual maps, as computed through the original boundary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {X Y X' Y' X'' Y'' : C}
  (f : X ⟶ Y) [Epi f] (g : X' ⟶ Y') [Epi g]
  (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)

@[simp]
theorem kernelComparisonObstructionMap_self :
    kernelComparisonObstructionMap F f f (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (kernelComparison f F))).1
  simp only [kernelComparisonObstructionMap_ι, kernel.map_id, F.map_id,
    id_comp, comp_id]

/-- The native cokernel map of the preceding first-derived arrows. -/
def kernelComparisonDerivedCokernelMap :
    cokernel ((F.leftDerived 1).map f) ⟶ cokernel ((F.leftDerived 1).map g) :=
  cokernel.map ((F.leftDerived 1).map f) ((F.leftDerived 1).map g)
    ((F.leftDerived 1).map a) ((F.leftDerived 1).map b)
    (by rw [← Functor.map_comp, w, Functor.map_comp])

@[reassoc (attr := simp)]
theorem kernelComparisonDerivedCokernelMap_π :
    cokernel.π ((F.leftDerived 1).map f) ≫ kernelComparisonDerivedCokernelMap F f g a b w =
      (F.leftDerived 1).map b ≫ cokernel.π ((F.leftDerived 1).map g) :=
  cokernel.π_desc _ _ _

@[simp]
theorem kernelComparisonDerivedCokernelMap_self :
    kernelComparisonDerivedCokernelMap F f f (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π ((F.leftDerived 1).map f))).1
  simp only [kernelComparisonDerivedCokernelMap_π, Functor.map_id, id_comp, comp_id]

/-- The original derived-boundary presentation commutes with the actual cokernel map. -/
@[reassoc]
theorem kernelComparisonDerivedCokernelIso_naturality :
    kernelComparisonDerivedCokernelMap F f g a b w ≫
        (kernelComparisonDerivedCokernelIso F g).hom =
      (kernelComparisonDerivedCokernelIso F f).hom ≫
        kernelComparisonObstructionMap F f g a b w := by
  apply (cancel_epi (cokernel.π ((F.leftDerived 1).map f))).1
  simpa only [Category.assoc, kernelComparisonDerivedCokernelMap_π_assoc,
    cokernel_π_kernelComparisonDerivedCokernelIso_hom,
    cokernel_π_kernelComparisonDerivedCokernelIso_hom_assoc] using
    kernelComparisonBoundary_naturality F f g a b w

@[reassoc]
theorem kernelComparisonDerivedCokernelIso_inv_naturality :
    kernelComparisonObstructionMap F f g a b w ≫
        (kernelComparisonDerivedCokernelIso F g).inv =
      (kernelComparisonDerivedCokernelIso F f).inv ≫
        kernelComparisonDerivedCokernelMap F f g a b w := by
  apply (cancel_mono (kernelComparisonDerivedCokernelIso F g).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, comp_id,
    kernelComparisonDerivedCokernelIso_naturality, Iso.inv_hom_id_assoc]

section Composition

variable (h : X'' ⟶ Y'') [Epi h] (c : X' ⟶ X'') (d : Y' ⟶ Y'')
  (z : g ≫ d = c ≫ h)

include w z in
private theorem compositeArrowSquare : f ≫ (b ≫ d) = (a ≫ c) ≫ h := by
  calc
    f ≫ (b ≫ d) = (f ≫ b) ≫ d := (Category.assoc _ _ _).symm
    _ = (a ≫ g) ≫ d := congrArg (fun t => t ≫ d) w
    _ = a ≫ (g ≫ d) := Category.assoc _ _ _
    _ = a ≫ (c ≫ h) := congrArg (fun t => a ≫ t) z
    _ = (a ≫ c) ≫ h := (Category.assoc _ _ _).symm

/-- Both obstruction maps act on the same original kernel tuple under composition. -/
theorem kernelComparisonObstructionMap_comp :
    kernelComparisonObstructionMap F f g a b w ≫
        kernelComparisonObstructionMap F g h c d z =
      kernelComparisonObstructionMap F f h (a ≫ c) (b ≫ d)
        (compositeArrowSquare f g a b w h c d z) := by
  have hk : kernel.map f h (a ≫ c) (b ≫ d)
      (compositeArrowSquare f g a b w h c d z) =
      kernel.map f g a b w ≫ kernel.map g h c d z := by
    apply (cancel_mono (kernel.ι h)).1
    simp only [kernel.map, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
  apply (cancel_mono (kernel.ι (kernelComparison h F))).1
  simp only [Category.assoc, kernelComparisonObstructionMap_ι,
    kernelComparisonObstructionMap_ι_assoc]
  rw [← F.map_comp, ← hk]

/-- Native cokernel maps obey the same compositional arrow law. -/
theorem kernelComparisonDerivedCokernelMap_comp :
    kernelComparisonDerivedCokernelMap F f g a b w ≫
        kernelComparisonDerivedCokernelMap F g h c d z =
      kernelComparisonDerivedCokernelMap F f h (a ≫ c) (b ≫ d)
        (compositeArrowSquare f g a b w h c d z) := by
  apply (cancel_epi (cokernel.π ((F.leftDerived 1).map f))).1
  simp only [Category.assoc, kernelComparisonDerivedCokernelMap_π,
    kernelComparisonDerivedCokernelMap_π_assoc, Functor.map_comp]

end Composition

end CategoryTheory.LeftDerivedDelta
