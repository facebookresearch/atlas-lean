/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.BoundaryImages
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Functorial outgoing images and their native cycle kernels

The index universe and complex shape are independent of the category universes.
The image projection, image inclusion, and kernel/cycle comparison retain their
actual differential coordinates. Isomorphism transport uses an isomorphism of
complexes; it does not assert boundary invariance under quasi-isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- The actual outgoing differential, regarded as an arrow. -/
def outgoingDifferentialFunctor (C : Type u) [Category.{v} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) : HomologicalComplex C c ⥤ Arrow C where
  obj L := Arrow.mk (L.dFrom j)
  map f := f.sqFrom j
  map_id L := Hom.sqFrom_id L j
  map_comp f g := Hom.sqFrom_comp f g j

/-- The outgoing image functor is the native image functor on differential arrows. -/
def outgoingBoundaryFunctor (C : Type u) [Category.{v} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) : HomologicalComplex C c ⥤ C :=
  outgoingDifferentialFunctor C c j ⋙ im (C := C)

@[simp] theorem outgoingBoundaryFunctor_obj (L : HomologicalComplex C c) (j : ι) :
    (outgoingBoundaryFunctor C c j).obj L = L.boundaryFrom j := rfl

@[simp] theorem outgoingBoundaryFunctor_map {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    (outgoingBoundaryFunctor C c j).map f = boundaryFromMap f j := rfl

/-- Additivity is proved on the original inclusions into the outgoing targets. -/
theorem boundaryFromMap_add {L L' : HomologicalComplex C c}
    (f g : L ⟶ L') (j : ι) :
    boundaryFromMap (f + g) j = boundaryFromMap f j + boundaryFromMap g j := by
  apply (cancel_mono (image.ι (L'.dFrom j))).1
  rw [Preadditive.add_comp, boundaryFromMap_ι, boundaryFromMap_ι, boundaryFromMap_ι]
  change image.ι (L.dFrom j) ≫ (f.next j + g.next j) = _
  exact Preadditive.comp_add _ _ _

instance outgoingBoundaryFunctor_additive (j : ι) :
    (outgoingBoundaryFunctor C c j).Additive where
  map_add f g := boundaryFromMap_add f g j

@[simp] theorem boundaryFromMap_zero (L L' : HomologicalComplex C c) (j : ι) :
    boundaryFromMap (0 : L ⟶ L') j = 0 :=
  (outgoingBoundaryFunctor C c j).map_zero L L'

/-- The canonical image projection is natural in the original degree. -/
def outgoingBoundaryProjection (C : Type u) [Category.{v} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) : eval C c j ⟶ outgoingBoundaryFunctor C c j where
  app L := factorThruImage (L.dFrom j)
  naturality _ _ f := (factor_boundaryFromMap f j).symm

/-- The original inclusion of each image into its outgoing target is natural. -/
def outgoingBoundaryInclusion (C : Type u) [Category.{v} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) :
    outgoingBoundaryFunctor C c j ⟶ eval C c (c.next j) where
  app L := image.ι (L.dFrom j)
  naturality _ _ f := boundaryFromMap_ι f j

/-- The outgoing differentials form the natural transformation between the two evaluations. -/
def outgoingDifferential (C : Type u) [Category.{v} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) : eval C c j ⟶ eval C c (c.next j) where
  app L := L.dFrom j
  naturality _ _ f := f.comm_from j

theorem outgoingBoundaryProjection_comp_inclusion (j : ι) :
    outgoingBoundaryProjection C c j ≫ outgoingBoundaryInclusion C c j =
      outgoingDifferential C c j := by
  ext L
  exact image.fac (L.dFrom j)

/-- Equality of image maps is detected by their actual inclusions. -/
theorem boundaryFromMap_eq_iff {L L' : HomologicalComplex C c}
    (f g : L ⟶ L') (j : ι) :
    boundaryFromMap f j = boundaryFromMap g j ↔
      image.ι (L.dFrom j) ≫ f.next j = image.ι (L.dFrom j) ≫ g.next j := by
  rw [← boundaryFromMap_ι f j, ← boundaryFromMap_ι g j]
  exact ⟨congrArg (· ≫ image.ι (L'.dFrom j)), (cancel_mono _).1⟩

/-- Vanishing of an image map concerns the restriction to the outgoing image. -/
theorem boundaryFromMap_eq_zero_iff {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    boundaryFromMap f j = 0 ↔ image.ι (L.dFrom j) ≫ f.next j = 0 := by
  rw [← cancel_mono (image.ι (L'.dFrom j)), boundaryFromMap_ι, zero_comp]

/-- The native kernel functor on the same outgoing differential arrows. -/
def outgoingKernelFunctor (C : Type u) [Category.{v} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) : HomologicalComplex C c ⥤ C :=
  outgoingDifferentialFunctor C c j ⋙ ker (C := C)

@[simp] theorem outgoingKernelFunctor_obj (L : HomologicalComplex C c) (j : ι) :
    (outgoingKernelFunctor C c j).obj L = kernel (L.dFrom j) := rfl

@[reassoc (attr := simp)]
theorem outgoingKernelFunctor_map_ι {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    (outgoingKernelFunctor C c j).map f ≫ kernel.ι (L'.dFrom j) =
      kernel.ι (L.dFrom j) ≫ f.f j := by
  exact kernel.lift_ι _ _ _

instance outgoingKernelFunctor_additive (j : ι) :
    (outgoingKernelFunctor C c j).Additive where
  map_add f g := by
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp, outgoingKernelFunctor_map_ι,
      outgoingKernelFunctor_map_ι, outgoingKernelFunctor_map_ι]
    change kernel.ι _ ≫ (f.f j + g.f j) = _
    exact Preadditive.comp_add _ _ _

/-- The inverse native kernel/cycle chart retains the original cycle inclusion. -/
@[reassoc (attr := simp)]
theorem kernelDFromIsoCycles_inv_ι (L : HomologicalComplex C c) (j : ι) :
    (L.kernelDFromIsoCycles j).inv ≫ kernel.ι (L.dFrom j) = L.iCycles j := by
  rw [← kernelDFromIsoCycles_hom_iCycles, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- The chosen kernel/cycle chart commutes with the actual complex map. -/
@[reassoc]
theorem kernelDFromIsoCycles_naturality {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    (outgoingKernelFunctor C c j).map f ≫ (L'.kernelDFromIsoCycles j).hom =
      (L.kernelDFromIsoCycles j).hom ≫ cyclesMap f j := by
  apply (cancel_mono (L'.iCycles j)).1
  simp only [Category.assoc, kernelDFromIsoCycles_hom_iCycles,
    outgoingKernelFunctor_map_ι, cyclesMap_i,
    kernelDFromIsoCycles_hom_iCycles_assoc]

/-- A natural isomorphism between native outgoing kernels and native cycles. -/
def outgoingKernelCyclesIso (C : Type u) [Category.{v} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) :
    outgoingKernelFunctor C c j ≅ cyclesFunctor C c j :=
  NatIso.ofComponents (fun L => L.kernelDFromIsoCycles j)
    (fun f => kernelDFromIsoCycles_naturality f j)

@[reassoc]
theorem kernelDFromIsoCycles_inv_naturality {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    cyclesMap f j ≫ (L'.kernelDFromIsoCycles j).inv =
      (L.kernelDFromIsoCycles j).inv ≫ (outgoingKernelFunctor C c j).map f :=
  (outgoingKernelCyclesIso C c j).inv.naturality f

/-- Transport of outgoing images uses the actual isomorphism of complexes. -/
def boundaryFromIso {L L' : HomologicalComplex C c} (e : L ≅ L') (j : ι) :
    L.boundaryFrom j ≅ L'.boundaryFrom j :=
  (outgoingBoundaryFunctor C c j).mapIso e

@[simp] theorem boundaryFromIso_hom {L L' : HomologicalComplex C c}
    (e : L ≅ L') (j : ι) :
    (boundaryFromIso e j).hom = boundaryFromMap e.hom j := rfl

@[simp] theorem boundaryFromIso_inv {L L' : HomologicalComplex C c}
    (e : L ≅ L') (j : ι) :
    (boundaryFromIso e j).inv = boundaryFromMap e.inv j := rfl

@[reassoc (attr := simp)]
theorem boundaryFromIso_hom_ι {L L' : HomologicalComplex C c}
    (e : L ≅ L') (j : ι) :
    (boundaryFromIso e j).hom ≫ image.ι (L'.dFrom j) =
      image.ι (L.dFrom j) ≫ e.hom.next j := boundaryFromMap_ι e.hom j

@[reassoc (attr := simp)]
theorem factor_boundaryFromIso {L L' : HomologicalComplex C c}
    (e : L ≅ L') (j : ι) :
    factorThruImage (L.dFrom j) ≫ (boundaryFromIso e j).hom =
      e.hom.f j ≫ factorThruImage (L'.dFrom j) := factor_boundaryFromMap e.hom j

@[simp] theorem boundaryFromIso_refl (L : HomologicalComplex C c) (j : ι) :
    boundaryFromIso (Iso.refl L) j = Iso.refl (L.boundaryFrom j) := by
  ext
  exact boundaryFromMap_id L j

@[simp] theorem boundaryFromIso_trans {L L' L'' : HomologicalComplex C c}
    (e : L ≅ L') (e' : L' ≅ L'') (j : ι) :
    boundaryFromIso (e ≪≫ e') j = boundaryFromIso e j ≪≫ boundaryFromIso e' j := by
  ext
  exact boundaryFromMap_comp e.hom e'.hom j

@[simp] theorem boundaryFromIso_symm {L L' : HomologicalComplex C c}
    (e : L ≅ L') (j : ι) :
    boundaryFromIso e.symm j = (boundaryFromIso e j).symm := rfl

/-- The image map is an isomorphism when its input is a complex isomorphism. -/
instance boundaryFromMap_isIso {L L' : HomologicalComplex C c}
    (f : L ⟶ L') [IsIso f] (j : ι) : IsIso (boundaryFromMap f j) := by
  change IsIso ((outgoingBoundaryFunctor C c j).map f)
  infer_instance

end HomologicalComplex

end
