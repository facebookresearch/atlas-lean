/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Filtrations from compatible maps to quotient diagrams

A natural transformation from the constant object `H` to an indexed
diagram gives a filtration of `H` by its component kernels. An exact
diagram through `H` maps epimorphically onto these filtration pieces.
The image-to-kernel isomorphisms preserve the original inclusions into `H`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI vI

namespace CategoryTheory.Filtration

variable {C : Type u} [Category.{v} C]
  {I : Type uI} [Category.{vI} I] {H : C} {D : I ⥤ C}

section Kernels

variable [HasZeroMorphisms C] [HasKernels C]

/-- Compatible maps out of `H` realize their kernels as a filtration of `H`. -/
def ofQuotientKernels (π : (Functor.const I).obj H ⟶ D) : Filtration H I where
  toMonoOver :=
    { obj i := MonoOver.mk (kernel.ι (π.app i))
      map {i j} f := MonoOver.homMk
        (kernel.map (π.app i) (π.app j) (𝟙 H) (D.map f) (π.naturality f).symm)
        (by
          change kernel.map (π.app i) (π.app j) (𝟙 H) (D.map f)
            (π.naturality f).symm ≫ kernel.ι (π.app j) = kernel.ι (π.app i)
          rw [kernel.map, kernel.lift_ι, Category.comp_id])
      map_id i := Subsingleton.elim _ _
      map_comp f g := Subsingleton.elim _ _ }

@[simp]
theorem ofQuotientKernels_obj (π : (Functor.const I).obj H ⟶ D) (i : I) :
    (ofQuotientKernels π).obj i = kernel (π.app i) := rfl

@[simp]
theorem ofQuotientKernels_ι (π : (Functor.const I).obj H ⟶ D) (i : I) :
    (ofQuotientKernels π).ι.app i = kernel.ι (π.app i) := rfl

/-- The filtration transitions retain the original kernel inclusions. -/
@[reassoc]
theorem ofQuotientKernels_map_ι (π : (Functor.const I).obj H ⟶ D)
    {i j : I} (f : i ⟶ j) :
    (ofQuotientKernels π).diagram.map f ≫ kernel.ι (π.app j) =
      kernel.ι (π.app i) := by
  change kernel.map (π.app i) (π.app j) (𝟙 H) (D.map f)
    (π.naturality f).symm ≫ kernel.ι (π.app j) = kernel.ι (π.app i)
  rw [kernel.map, kernel.lift_ι, Category.comp_id]

/-- A compatible diagram killed by the quotient maps factors through the kernel filtration. -/
def kernelRealizationMap (T : I ⥤ C) (α : T ⟶ (Functor.const I).obj H)
    (π : (Functor.const I).obj H ⟶ D) (z : ∀ i, α.app i ≫ π.app i = 0) :
    T ⟶ (ofQuotientKernels π).diagram where
  app i := kernel.lift (π.app i) (α.app i) (z i)
  naturality {i j} f := by
    apply (cancel_mono (kernel.ι (π.app j))).1
    change (T.map f ≫ kernel.lift (π.app j) (α.app j) (z j)) ≫
        kernel.ι (π.app j) =
      (kernel.lift (π.app i) (α.app i) (z i) ≫
        kernel.map (π.app i) (π.app j) (𝟙 H) (D.map f) (π.naturality f).symm) ≫
          kernel.ι (π.app j)
    simp only [Category.assoc, kernel.map, kernel.lift_ι,
      kernel.lift_ι_assoc, Category.comp_id]
    have h := α.naturality f
    change T.map f ≫ α.app j = α.app i ≫ 𝟙 H at h
    exact h.trans (Category.comp_id _)

@[reassoc]
theorem kernelRealizationMap_ι (T : I ⥤ C) (α : T ⟶ (Functor.const I).obj H)
    (π : (Functor.const I).obj H ⟶ D) (z : ∀ i, α.app i ≫ π.app i = 0) (i : I) :
    (kernelRealizationMap T α π z).app i ≫ kernel.ι (π.app i) = α.app i :=
  kernel.lift_ι _ _ _

end Kernels

section Abelian

variable [Abelian C]

/-- Exactness of the original diagram earns epimorphic realization of every piece. -/
theorem kernelRealizationMap_epi (T : I ⥤ C) (α : T ⟶ (Functor.const I).obj H)
    (π : (Functor.const I).obj H ⟶ D) (z : ∀ i, α.app i ≫ π.app i = 0)
    (h : ∀ i, (ShortComplex.mk (α.app i) (π.app i) (z i)).Exact) (i : I) :
    Epi ((kernelRealizationMap T α π z).app i) :=
  (h i).epi_kernelLift

/-- The images of an exact diagram are the realized kernel pieces. -/
def kernelRealizationImageIso (T : I ⥤ C) (α : T ⟶ (Functor.const I).obj H)
    (π : (Functor.const I).obj H ⟶ D) (z : ∀ i, α.app i ≫ π.app i = 0)
    (h : ∀ i, (ShortComplex.mk (α.app i) (π.app i) (z i)).Exact) (i : I) :
    image (α.app i) ≅ (ofQuotientKernels π).obj i := by
  letI : IsIso (imageToKernel' (α.app i) (π.app i) (z i)) := (h i).isIso_imageToKernel'
  exact asIso (imageToKernel' (α.app i) (π.app i) (z i))

/-- The image chart preserves the given map into the original object `H`. -/
@[reassoc]
theorem kernelRealizationImageIso_ι (T : I ⥤ C) (α : T ⟶ (Functor.const I).obj H)
    (π : (Functor.const I).obj H ⟶ D) (z : ∀ i, α.app i ≫ π.app i = 0)
    (h : ∀ i, (ShortComplex.mk (α.app i) (π.app i) (z i)).Exact) (i : I) :
    (kernelRealizationImageIso T α π z h i).hom ≫ kernel.ι (π.app i) =
      image.ι (α.app i) := by
  change imageToKernel' (α.app i) (π.app i) (z i) ≫ kernel.ι (π.app i) = _
  exact kernel.lift_ι _ _ _

end Abelian

end CategoryTheory.Filtration
