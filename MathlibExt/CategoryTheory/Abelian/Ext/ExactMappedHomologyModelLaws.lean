/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyCycleModels
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyComposition

/-!
# Original exact-functor identity and composition on homology cycle models

The actual exact cycle maps retain their original identity and composition.
Relative killed-cycle and target-span boundary containment then gives the same
laws on the original homology kernel/image/cokernel quotient models. All laws
are proved on original representatives across independent Ext worlds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **The actual identity exact functor retains original killed-cycle vectors.**
For original `b,r,m,z`, the native identity exact killed-cycle map sends `z` to itself.

Source: original exact coefficient identity on middle vectors and relative subtype extensionality.
-/
theorem exactMappedKilledCycleMap_id (z : coefficientKilledCycles r b m) :
    exactMappedKilledCycleMap (𝟭 C) r b m z = z := by
  apply Subtype.ext
  apply Subtype.ext
  exact exactCoefficientLinearMap_id r S.X₂ m z.val.val

/-- **The actual identity exact functor retains original kernel-model quotient classes.**
For original `b,r,m`, the exact identity map of `Z_0(b)/B_0(b)` is the native identity.

Source: original exact killed-cycle identity and native quotient representatives.
-/
theorem exactMappedKernelModelMap_id
    (z : coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) :
    exactMappedKernelModelMap (𝟭 C) r b m z = z := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactMappedKilledCycleMap (𝟭 C) r b m x) = Submodule.Quotient.mk x
  rw [exactMappedKilledCycleMap_id]

/-- **The actual identity exact functor retains original cokernel-model target-cycle classes.**
For original `b,r,m`, the identity map of the actual target-span quotient is the
native identity on every original target-cycle representative.

Source: original exact coefficient identity and actual target-span quotient mapping.
-/
theorem exactMappedCokernelModelMap_id
    (z : coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) :
    exactMappedCokernelModelMap (𝟭 C) r b m z = z := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactCoefficientCycleLinearMap (𝟭 C) r T m x) =
    Submodule.Quotient.mk x
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact exactCoefficientLinearMap_id r T.X₂ m x.val

/-- **The actual identity exact functor retains original image-cycle quotient classes.**
For original `b,r,m`, the exact identity map is identity on the actual cycle-image
relative quotient, with its original target boundary predicate.

Source: original exact middle-vector identity and actual image quotient representatives.
-/
theorem exactMappedImageModelMap_id
    (z : coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) :
    exactMappedImageModelMap (𝟭 C) r b m z = z := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactMappedImageCycleMap (𝟭 C) r b m x) = Submodule.Quotient.mk x
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  apply Subtype.ext
  exact exactCoefficientLinearMap_id r T.X₂ m x.val.val

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Composed exact functors retain the actual original killed-cycle map law.**
For original `F:C→D`, `G:D→E`, `b,r,m,z`, \((GF)_{Z_0}(z)=G_{Z_0}(F_{Z_0}(z))\).

Source: original exact cycle-map composition on the actual source-cycle subtype.
-/
theorem exactMappedKilledCycleMap_comp (z : coefficientKilledCycles r b m) :
    exactMappedKilledCycleMap (F ⋙ G) r b m z =
      exactMappedKilledCycleMap G (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m
        (exactMappedKilledCycleMap F r b m z) := by
  apply Subtype.ext
  exact exactCoefficientCycleLinearMap_comp (F := F) (r := r) (G := G) S m z.val

/-- **Composed exact functors retain the actual original kernel-model quotient law.**
For original `F,G,b,r,m`, the exact kernel-model quotient map of `F⋙G` equals
the two actual original maps composed on every killed-cycle quotient representative.

Source: earned original killed-cycle composition and native quotient mapping.
-/
theorem exactMappedKernelModelMap_comp
    (z : coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) :
    exactMappedKernelModelMap (F ⋙ G) r b m z =
      exactMappedKernelModelMap G (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m
        (exactMappedKernelModelMap F r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactMappedKilledCycleMap (F ⋙ G) r b m x) =
    Submodule.Quotient.mk (exactMappedKilledCycleMap G (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map b) m (exactMappedKilledCycleMap F r b m x))
  exact congrArg Submodule.Quotient.mk (exactMappedKilledCycleMap_comp r b m F G x)

/-- **Composed exact functors retain the actual original cokernel-model quotient law.**
For original `F,G,b,r,m`, the target-span quotient map of `F⋙G` is the two
actual original quotient maps composed, with the original target-cycle images.

Source: actual exact cycle-map composition and original target-span quotient representatives.
-/
theorem exactMappedCokernelModelMap_comp
    (z : coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) :
    exactMappedCokernelModelMap (F ⋙ G) r b m z =
      exactMappedCokernelModelMap G (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m
        (exactMappedCokernelModelMap F r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactCoefficientCycleLinearMap (F ⋙ G) r T m x) =
    Submodule.Quotient.mk (exactCoefficientCycleLinearMap G (r.map F)
      (T.map (exactCoefficientFunctor F)) m (exactCoefficientCycleLinearMap F r T m x))
  exact congrArg Submodule.Quotient.mk
    (exactCoefficientCycleLinearMap_comp (F := F) (r := r) (G := G) T m x)

/-- **Composed exact functors retain the actual original image-model quotient law.**
For original `F,G,b,r,m`, the cycle-image relative quotient map of `F⋙G` equals
the two actual exact quotient maps on every original image-cycle class.

Source: original exact target-cycle composition and actual image quotient representatives.
-/
theorem exactMappedImageModelMap_comp
    (z : coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) :
    exactMappedImageModelMap (F ⋙ G) r b m z =
      exactMappedImageModelMap G (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m
        (exactMappedImageModelMap F r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactMappedImageCycleMap (F ⋙ G) r b m x) =
    Submodule.Quotient.mk (exactMappedImageCycleMap G (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map b) m (exactMappedImageCycleMap F r b m x))
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact exactCoefficientCycleLinearMap_comp (F := F) (r := r) (G := G) T m x.val

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
