/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalHopfNatIso
public import MathlibExt.CategoryTheory.Monoidal.LocalHopfComponentIso
public import MathlibExt.CategoryTheory.Monoidal.LocalHopfRestrictedNatIso
public import MathlibExt.CategoryTheory.Monoidal.LocalHopfNatTransComposition
public import MathlibExt.Algebra.Category.ModuleCat.FreeAugmentationFunctor
public import MathlibExt.CategoryTheory.Monoidal.Types.Hopf
public import MathlibExtTest.Algebra.Homology.HomologyBialgebra.IntegralCyclicGroupTests
public import Mathlib.Tactic

/-!
# A noninvertible natural Hopf augmentation client

The native integral free module on the actual infinite cyclic group
has its native group-algebra Hopf structure. The actual monoidal
free-module augmentation induces a Hopf image component to the
constant native tensor-unit image. Every original basis vector maps
to one, so the difference of generator and inverse basis vectors is
a nonzero element annihilated by the actual augmentation.

Multiplication, coproduct, unit, counit and antipode preservation
come from the constructed generic component. No output law is
supplied. An actual monoidal presentation isomorphism also gives
the native inverse Hopf image comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

namespace HomologicalComplex.HomologyBialgebra.HopfNaturalAugmentationTests

open IntegralCyclicGroupTests

local notation "MC" => ModuleCat.{0} ℤ
local notation "F" => ModuleCat.free ℤ
local notation "G" => Functor.constantUnit (Type) MC

local instance : F.LaxBraided := ModuleCat.FreeBraided.laxBraided ℤ

/-- The actual integral group-algebra Hopf image. -/
def sourceImage : Hopf MC := Hopf.LocalImage.object F sourceHopf.X

/-- The actual constant tensor-unit Hopf image of that same source group. -/
def targetImage : Hopf MC := Hopf.LocalImage.object G sourceHopf.X

/-- The actual monoidal natural-transformation component is a native Hopf morphism. -/
def augmentation : sourceImage ⟶ targetImage :=
  Hopf.LocalImage.component F G (ModuleCat.FreeAugmentation.augmentation ℤ) sourceHopf

def basis (i : ℤ) : sourceImage.X := ModuleCat.freeMk (γ i)

/-- The actual output Hopf augmentation is the original monoidal free-module component. -/
theorem augmentation_base :
    augmentation.hom.hom.hom = (ModuleCat.FreeAugmentation.augmentation ℤ).app sourceHopf.X := rfl

@[simp] theorem augmentation_basis (i : ℤ) : augmentation.hom.hom.hom (basis i) = 1 :=
  ModuleCat.FreeAugmentation.augmentation_freeMk ℤ sourceHopf.X (γ i)

/-- The actual original integral basis vector is nonzero. -/
theorem basis_ne_zero (i : ℤ) : basis i ≠ 0 := by
  intro h
  have q := congrArg (fun z : (Γ : Type) →₀ ℤ => z (γ i)) h
  norm_num [basis, ModuleCat.freeMk] at q

/-- The actual source multiplication adds group exponents. -/
theorem mul_basis (i j : ℤ) :
    MonObj.mul (X := sourceImage.X) (basis i ⊗ₜ[ℤ] basis j) = basis (i + j) := by
  change F.map (MonObj.mul (X := sourceHopf.X))
    (μ F sourceHopf.X sourceHopf.X (basis i ⊗ₜ[ℤ] basis j)) = _
  rw [ModuleCat.free_μ_freeMk_tmul_freeMk, ModuleCat.free_map_apply]
  rfl

/-- The actual source antipode takes a basis vector to its inverse basis vector. -/
theorem antipode_basis (i : ℤ) :
    HopfObj.antipode (X := sourceImage.X) (basis i) = basis (-i) := by
  change F.map (HopfObj.antipode (X := sourceHopf.X)) (basis i) = _
  rw [ModuleCat.free_map_apply]
  rfl

/-- The actual source coproduct is grouplike on these original nonzero basis vectors. -/
theorem comul_basis (i : ℤ) :
    ComonObj.comul (X := sourceImage.X) (basis i) = basis i ⊗ₜ[ℤ] basis i := by
  apply (Functor.Monoidal.μIso F sourceHopf.X sourceHopf.X).toLinearEquiv.injective
  have q := congrArg (fun f => f (basis i))
    (Bimon.LocalImage.object_comul_tensorator F sourceHopf.toBimon)
  change μ F sourceHopf.X sourceHopf.X
      (ComonObj.comul (X := sourceImage.X) (basis i)) =
    F.map (ComonObj.comul (X := sourceHopf.X)) (basis i) at q
  rw [ModuleCat.free_map_apply] at q
  simpa only [ModuleCat.free_μ_freeMk_tmul_freeMk] using q

/-- The original group generator and inverse give a nonzero integral augmentation-kernel class. -/
def kernelClass : sourceImage.X := basis 1 - basis (-1)

theorem kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  have q := congrArg (fun z : (Γ : Type) →₀ ℤ => z (γ 1)) h
  norm_num [kernelClass, basis, ModuleCat.freeMk, γ] at q

/-- The actual noninvertible Hopf component annihilates that actual nonzero class. -/
theorem augmentation_kernelClass : augmentation.hom.hom.hom kernelClass = 0 := by
  simp only [kernelClass, map_sub, augmentation_basis, sub_self]

/-- The actual augmentation component is not an isomorphism. -/
theorem augmentation_not_isIso : ¬ IsIso augmentation := by
  intro h
  letI := h
  let forget : Hopf MC ⥤ MC := inducedFunctor Hopf.toBimon ⋙ Bimon.forget MC
  letI : IsIso (forget.map augmentation) := by infer_instance
  have hi : Function.Injective (forget.map augmentation) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply kernelClass_ne_zero
  exact hi (by simpa only [map_zero] using augmentation_kernelClass)

/-- Actual joint source support is supplied by the native strong free and constant-unit functors. -/
def joint : Hopf.LocalImage.JointSupported F G where
  obj := sourceHopf
  property := ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩

/-- The actual generic Hopf natural transformation has this same augmentation component. -/
theorem componentNatTrans_augmentation :
    (Hopf.LocalImage.componentNatTrans F G (ModuleCat.FreeAugmentation.augmentation ℤ)).app joint =
      augmentation := rfl

local notation "L" => (𝟭 (Type) ⋙ F)

/-- The actual original presentation of the free functor has the same source support. -/
def leftPresented : Hopf.LocalImage.Supported L where
  obj := sourceHopf
  property := ⟨inferInstance, inferInstance⟩

/-- The actual native monoidal functor-unitor isomorphism yields an inverse Hopf image comparison. -/
def presentationIso :
    (Hopf.LocalImage.functor L).obj leftPresented ≅
      (Hopf.LocalImage.supportFunctor L F F.leftUnitor ⋙ Hopf.LocalImage.functor F).obj leftPresented :=
  Hopf.LocalImage.componentIso L F F.leftUnitor leftPresented

/-- The native presentation comparison retains the actual original basis vector. -/
theorem presentationIso_basis (i : ℤ) :
    presentationIso.hom.hom.hom.hom (ModuleCat.freeMk (γ i)) = basis i := rfl

/-- The actual terminal group supplies a locally invertible component of the globally noninvertible augmentation. -/
def terminalSource : Hopf (Type) := Hopf.Types.object (GrpCat.of PUnit)

theorem terminal_component_isIso :
    IsIso ((ModuleCat.FreeAugmentation.augmentation ℤ).app terminalSource.X) := by
  change IsIso ((ModuleCat.FreeAugmentation.augmentation ℤ).app (𝟙_ (Type)))
  rw [ModuleCat.FreeAugmentation.augmentation_unit]
  infer_instance

/-- Actual local carrier invertibility selects the native supported terminal source. -/
def terminalSupported :
    Hopf.LocalImage.CarrierIsoSupported F G (ModuleCat.FreeAugmentation.augmentation ℤ) where
  obj := terminalSource
  property :=
    ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩, terminal_component_isIso⟩

/-- The actual restricted Hopf natural isomorphism at the terminal group. -/
def terminalIso := Hopf.LocalImage.carrierComponentIso F G
  (ModuleCat.FreeAugmentation.augmentation ℤ) terminalSupported

theorem terminalIso_basis :
    terminalIso.hom.hom.hom.hom (ModuleCat.freeMk PUnit.unit) = (1 : ℤ) :=
  ModuleCat.FreeAugmentation.augmentation_freeMk ℤ terminalSource.X PUnit.unit

example : basis 1 ≠ 0 := basis_ne_zero 1

example : kernelClass ≠ 0 ∧ augmentation.hom.hom.hom kernelClass = 0 :=
  ⟨kernelClass_ne_zero, augmentation_kernelClass⟩

example : ¬ IsIso augmentation := augmentation_not_isIso

example : augmentation.hom.hom.hom (basis 1) = 1 := augmentation_basis 1

example : MonObj.mul (X := sourceImage.X) (basis 1 ⊗ₜ[ℤ] basis 1) = basis 2 ∧ basis 2 ≠ 0 :=
  ⟨mul_basis 1 1, basis_ne_zero 2⟩

example : ComonObj.comul (X := sourceImage.X) (basis 1) = basis 1 ⊗ₜ[ℤ] basis 1 :=
  comul_basis 1

example : HopfObj.antipode (X := sourceImage.X) (basis 1) = basis (-1) :=
  antipode_basis 1

example : augmentation.hom.hom.hom ≫ HopfObj.antipode (X := targetImage.X) =
    HopfObj.antipode (X := sourceImage.X) ≫ augmentation.hom.hom.hom :=
  Hopf.LocalImage.component_antipode F G (ModuleCat.FreeAugmentation.augmentation ℤ) sourceHopf

example : augmentation.hom.hom.hom ≫ ComonObj.comul (X := targetImage.X) =
    ComonObj.comul (X := sourceImage.X) ≫
      (augmentation.hom.hom.hom ⊗ₘ augmentation.hom.hom.hom) :=
  Hopf.LocalImage.component_comul F G (ModuleCat.FreeAugmentation.augmentation ℤ) sourceHopf

example : MonObj.one (X := sourceImage.X) ≫ augmentation.hom.hom.hom =
    MonObj.one (X := targetImage.X) :=
  Hopf.LocalImage.component_one F G (ModuleCat.FreeAugmentation.augmentation ℤ) sourceHopf

example : MonObj.mul (X := sourceImage.X) ≫ augmentation.hom.hom.hom =
    (augmentation.hom.hom.hom ⊗ₘ augmentation.hom.hom.hom) ≫ MonObj.mul (X := targetImage.X) :=
  Hopf.LocalImage.component_mul F G (ModuleCat.FreeAugmentation.augmentation ℤ) sourceHopf

example : augmentation.hom.hom.hom ≫ ComonObj.counit (X := targetImage.X) =
    ComonObj.counit (X := sourceImage.X) :=
  Hopf.LocalImage.component_counit F G (ModuleCat.FreeAugmentation.augmentation ℤ) sourceHopf

example : presentationIso.hom.hom.hom.hom (ModuleCat.freeMk (γ 1)) = basis 1 ∧ basis 1 ≠ 0 :=
  ⟨presentationIso_basis 1, basis_ne_zero 1⟩

example : (Hopf.LocalImage.supportFunctor L F F.leftUnitor).obj leftPresented =
    (Hopf.LocalImage.supportEquivalence L F F.leftUnitor).functor.obj leftPresented := rfl

example : IsIso (Hopf.LocalImage.component F G
    (ModuleCat.FreeAugmentation.augmentation ℤ) terminalSource) := by
  letI := terminal_component_isIso
  exact Hopf.LocalImage.component_isIso F G
    (ModuleCat.FreeAugmentation.augmentation ℤ) terminalSource

example : terminalIso.hom.hom.hom.hom (ModuleCat.freeMk PUnit.unit) = (1 : ℤ) :=
  terminalIso_basis

end HomologicalComplex.HomologyBialgebra.HopfNaturalAugmentationTests
