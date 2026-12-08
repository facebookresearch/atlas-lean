/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.HopfPrimitiveAntipode
public import MathlibExt.CategoryTheory.Monoidal.HopfAugmentationAntipode
public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitivePoints
public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitiveNatTrans
public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitiveNaturality
public import MathlibExt.RingTheory.Coalgebra.SkewPrimitiveDifference
public import MathlibExtTest.Algebra.Homology.HomologyBialgebra.HopfNaturalAugmentationTests

/-!
# A nonzero integral skew-primitive kernel client

The generator and inverse points of the retained integral group-algebra
Hopf object give a genuine nonzero element of their skew-primitive kernel.
Its inclusion is the original basis difference. Its normalized class and
its image under the actual noninvertible Hopf augmentation vanish.
The descended antipode and augmentation splitting have explicit values.
The actual identity-functor kernel comparison transports this nonzero
class, while the canonical ordinary primitive antipode is minus identity.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped TensorProduct ComonObj HopfObj

namespace HomologicalComplex.HomologyBialgebra.SkewPrimitiveKernelTests

open IntegralCyclicGroupTests HopfNaturalAugmentationTests

local notation "MC" => ModuleCat.{0} ℤ
local notation "F" => ModuleCat.free ℤ
local notation "G" => Functor.constantUnit (Type) MC

local instance : F.LaxBraided := ModuleCat.FreeBraided.laxBraided ℤ
attribute [local instance] ComonObj.instTensorUnit

/-- The actual chosen group point, before taking its free Hopf image. -/
def sourcePoint (i : ℤ) : 𝟙_ (Type) ⟶ sourceHopf.X := fun _ => γ i

instance sourcePoint_isComonHom (i : ℤ) : IsComonHom (sourcePoint i) where
  hom_counit := by funext x; cases x; rfl
  hom_comul := by funext x; cases x; rfl

/-- The actual transported group-like point in the integral native Hopf image. -/
def point (i : ℤ) : 𝟙_ MC ⟶ sourceImage.X :=
  Bimon.LocalImage.skewPoint F (sourcePoint i)

instance point_isComonHom (i : ℤ) : IsComonHom (point i) :=
  Bimon.LocalImage.skewPoint_isComonHom F sourceHopf.toBimon (sourcePoint i)

@[simp] theorem point_one (i : ℤ) : point i (1 : ℤ) = basis i := by
  change F.map (sourcePoint i) (ε F (1 : ℤ)) = basis i
  rw [ModuleCat.free_ε_one, ModuleCat.free_map_apply]
  rfl

theorem point_apply (i r : ℤ) : point i r = r • basis i := by
  calc
    point i r = point i (r • (1 : ℤ)) := by simp
    _ = r • point i (1 : ℤ) := map_smul (point i) r 1
    _ = r • basis i := by rw [point_one]

/-- The actual two-point skew kernel of generator and inverse. -/
abbrev kernelObject : MC := ComonObj.SkewPrimitives.object (point 1) (point (-1))

/-- The canonical group-like difference evaluated at one in the native kernel. -/
def x : kernelObject := ComonObj.SkewPrimitives.difference (point 1) (point (-1)) (1 : ℤ)

/-- Inclusion recovers the old nonzero integral basis difference exactly. -/
theorem x_inclusion : ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x = kernelClass := by
  have q := congrArg (fun f : 𝟙_ MC ⟶ sourceImage.X => f (1 : ℤ))
    (ComonObj.SkewPrimitives.difference_ι (point 1) (point (-1)))
  change ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x = point 1 1 - point (-1) 1 at q
  simpa only [point_one, kernelClass] using q

/-- The kernel element is nonzero because its original inclusion is nonzero. -/
theorem x_ne_zero : x ≠ 0 := by
  intro h
  apply kernelClass_ne_zero
  rw [← x_inclusion, h, map_zero]

/-- The original point difference has its actual skew coproduct value. -/
theorem kernelClass_skew_comul :
    ComonObj.comul (X := sourceImage.X) kernelClass =
      basis 1 ⊗ₜ[ℤ] kernelClass + kernelClass ⊗ₜ[ℤ] basis (-1) := by
  rw [kernelClass, map_sub, comul_basis, comul_basis, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul]
  abel

/-- Its inclusion has zero counit by the derived generic counit theorem. -/
theorem x_counit :
    ComonObj.counit (X := sourceImage.X) (ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x) = 0 := by
  have q := ComonObj.SkewPrimitives.counit_eq_zero (point 1) (point (-1))
    (by simpa using IsComonHom.hom_counit (point 1))
    (by simpa using IsComonHom.hom_counit (point (-1)))
    (ComonObj.SkewPrimitives.ι (point 1) (point (-1))) (kernel.condition (ComonObj.SkewPrimitives.equation (point 1) (point (-1))))
  exact congrArg (fun f : kernelObject ⟶ 𝟙_ MC => f x) q

/-- The nonzero difference has zero normalized skew-primitive class. -/
theorem x_normalized : ComonObj.SkewPrimitives.π (point 1) (point (-1)) x = 0 := by
  have q := congrArg (fun f : 𝟙_ MC ⟶ ComonObj.SkewPrimitives.normalized (point 1) (point (-1)) => f (1 : ℤ))
    (ComonObj.SkewPrimitives.difference_π (point 1) (point (-1)))
  exact q

/-- The actual augmentation-kernel element obtained by the proved counit descent. -/
def augmentationClass : ComonObj.Augmentation.object sourceImage.X :=
  ComonObj.SkewPrimitives.toAugmentation (point 1) (point (-1)) x

theorem augmentationClass_inclusion : ComonObj.Augmentation.ι sourceImage.X augmentationClass = kernelClass := by
  have q := congrArg (fun f : kernelObject ⟶ sourceImage.X => f x)
    (ComonObj.SkewPrimitives.toAugmentation_ι (point 1) (point (-1)))
  change ComonObj.Augmentation.ι sourceImage.X augmentationClass = ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x at q
  rw [x_inclusion] at q
  exact q

theorem augmentationClass_ne_zero : augmentationClass ≠ 0 := by
  intro h
  apply kernelClass_ne_zero
  rw [← augmentationClass_inclusion, h, map_zero]

/-- The reversed antipode kernel has the actual negative basis difference after inclusion. -/
theorem skewAntipode_inclusion :
    ComonObj.SkewPrimitives.ι (ComonObj.SkewPrimitives.antipodePoint (point (-1))) (ComonObj.SkewPrimitives.antipodePoint (point 1))
        (ComonObj.SkewPrimitives.antipode (point 1) (point (-1)) x) = -kernelClass := by
  have q := congrArg (fun f : kernelObject ⟶ sourceImage.X => f x)
    (ComonObj.SkewPrimitives.antipode_ι (point 1) (point (-1)))
  change ComonObj.SkewPrimitives.ι (ComonObj.SkewPrimitives.antipodePoint (point (-1))) (ComonObj.SkewPrimitives.antipodePoint (point 1))
      (ComonObj.SkewPrimitives.antipode (point 1) (point (-1)) x) =
    HopfObj.antipode (X := sourceImage.X) (ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x) at q
  rw [x_inclusion, kernelClass, map_sub, antipode_basis, antipode_basis] at q
  simpa only [neg_neg, kernelClass, neg_sub] using q

/-- The actual augmentation restriction has the same negative inclusion value. -/
theorem augmentationAntipode_inclusion :
    ComonObj.Augmentation.ι sourceImage.X (ComonObj.Augmentation.antipode sourceImage.X augmentationClass) = -kernelClass := by
  have q := congrArg (fun f : ComonObj.Augmentation.object sourceImage.X ⟶ sourceImage.X => f augmentationClass)
    (ComonObj.Augmentation.antipode_ι (A := sourceImage.X))
  change ComonObj.Augmentation.ι sourceImage.X (ComonObj.Augmentation.antipode sourceImage.X augmentationClass) =
    HopfObj.antipode (X := sourceImage.X) (ComonObj.Augmentation.ι sourceImage.X augmentationClass) at q
  rw [augmentationClass_inclusion, kernelClass, map_sub, antipode_basis, antipode_basis] at q
  simpa only [neg_neg, kernelClass, neg_sub] using q

theorem antipodePoint_point (i : ℤ) : ComonObj.SkewPrimitives.antipodePoint (point i) = point (-i) := by
  ext r
  change HopfObj.antipode (X := sourceImage.X) (point i r) = point (-i) r
  rw [point_apply, point_apply, map_smul, antipode_basis]

/-- Actual transported points in the constant-unit Hopf image. -/
def targetPoint (i : ℤ) : 𝟙_ MC ⟶ targetImage.X :=
  Bimon.LocalImage.skewPoint G (sourcePoint i)

instance targetPoint_isComonHom (i : ℤ) : IsComonHom (targetPoint i) :=
  Bimon.LocalImage.skewPoint_isComonHom G sourceHopf.toBimon (sourcePoint i)

/-- The new skew component of the actual published noninvertible Hopf augmentation. -/
def skewAugmentation : kernelObject ⟶ ComonObj.SkewPrimitives.object (targetPoint 1) (targetPoint (-1)) :=
  Bimon.LocalImage.skewComponent F G (ModuleCat.FreeAugmentation.augmentation ℤ)
    sourceHopf.toBimon (sourcePoint 1) (sourcePoint (-1))

/-- This genuine noninvertible comparison annihilates the genuine nonzero kernel class. -/
theorem skewAugmentation_x : skewAugmentation x = 0 := by
  have hi : Function.Injective (ComonObj.SkewPrimitives.ι (targetPoint 1) (targetPoint (-1))) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  rw [map_zero]
  have q := congrArg (fun f : kernelObject ⟶ targetImage.X => f x)
    (Bimon.LocalImage.skewComponent_ι F G (ModuleCat.FreeAugmentation.augmentation ℤ)
      sourceHopf.toBimon (sourcePoint 1) (sourcePoint (-1)))
  change ComonObj.SkewPrimitives.ι (targetPoint 1) (targetPoint (-1)) (skewAugmentation x) =
    augmentation.hom.hom.hom (ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x) at q
  rw [x_inclusion, augmentation_kernelClass] at q
  exact q

theorem skewAugmentation_not_isIso : ¬ IsIso skewAugmentation := by
  intro h
  letI := h
  have hi : Function.Injective skewAugmentation := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply x_ne_zero
  exact hi (by simpa only [map_zero] using skewAugmentation_x)

/-- The actual identity functor preserves the selected native kernel and earns its comparison. -/
def identityComparison :=
  Bimon.LocalImage.skewIso (𝟭 MC) sourceImage.toBimon (point 1) (point (-1))

/-- The earned comparison retains the actual nonzero kernel inclusion. -/
theorem identityComparison_inclusion :
    ComonObj.SkewPrimitives.ι
      (show 𝟙_ MC ⟶ (Bimon.LocalImage.object (𝟭 MC) sourceImage.toBimon).X.X from
        Bimon.LocalImage.skewPoint (𝟭 MC) (point 1))
      (show 𝟙_ MC ⟶ (Bimon.LocalImage.object (𝟭 MC) sourceImage.toBimon).X.X from
        Bimon.LocalImage.skewPoint (𝟭 MC) (point (-1)))
      (identityComparison.hom x) = kernelClass := by
  have q := congrArg (fun f : kernelObject ⟶ sourceImage.X => f x)
    (Bimon.LocalImage.skewComparison_ι (𝟭 MC) sourceImage.toBimon (point 1) (point (-1)))
  simpa only [identityComparison, ← Bimon.LocalImage.skewIso_hom,
    Functor.id_map, x_inclusion] using q

example : x ≠ 0 ∧ ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x = kernelClass :=
  ⟨x_ne_zero, x_inclusion⟩

example : ComonObj.counit (X := sourceImage.X) (ComonObj.SkewPrimitives.ι (point 1) (point (-1)) x) = 0 := x_counit

example : ComonObj.comul (X := sourceImage.X) kernelClass =
    basis 1 ⊗ₜ[ℤ] kernelClass + kernelClass ⊗ₜ[ℤ] basis (-1) := kernelClass_skew_comul

example : ComonObj.SkewPrimitives.π (point 1) (point (-1)) x = 0 := x_normalized

example : augmentationClass ≠ 0 ∧ ComonObj.Augmentation.ι sourceImage.X augmentationClass = kernelClass :=
  ⟨augmentationClass_ne_zero, augmentationClass_inclusion⟩

example : ComonObj.SkewPrimitives.ι (ComonObj.SkewPrimitives.antipodePoint (point (-1))) (ComonObj.SkewPrimitives.antipodePoint (point 1))
    (ComonObj.SkewPrimitives.antipode (point 1) (point (-1)) x) = -kernelClass := skewAntipode_inclusion

example : ComonObj.Augmentation.ι sourceImage.X (ComonObj.Augmentation.antipode sourceImage.X augmentationClass) = -kernelClass :=
  augmentationAntipode_inclusion

example : ComonObj.SkewPrimitives.antipodePoint (point 1) = point (-1) := antipodePoint_point 1

example : skewAugmentation x = 0 ∧ ¬ IsIso skewAugmentation :=
  ⟨skewAugmentation_x, skewAugmentation_not_isIso⟩

example : IsIso identityComparison.hom := inferInstance

example : CategoryTheory.HopfObj.Primitives.antipode sourceImage.X =
    -𝟙 (ComonObj.primitives sourceImage.X (MonObj.one (X := sourceImage.X))) :=
  CategoryTheory.HopfObj.Primitives.antipode_eq_neg_id

example : CategoryTheory.HopfObj.Primitives.antipode sourceImage.X ≫
      CategoryTheory.HopfObj.Primitives.antipode sourceImage.X =
    𝟙 (ComonObj.primitives sourceImage.X (MonObj.one (X := sourceImage.X))) :=
  CategoryTheory.HopfObj.Primitives.antipode_antipode

end HomologicalComplex.HomologyBialgebra.SkewPrimitiveKernelTests
