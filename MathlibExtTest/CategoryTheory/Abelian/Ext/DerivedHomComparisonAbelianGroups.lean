/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparisonRawZero
import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomResolutionPresentation
import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionComparison
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Nonzero and torsion clients of the derived Hom comparison

Integer evaluation represents the identity functor on abelian groups. The
class of the map taking `1` to `2` remains nonzero under the actual derived
comparison, whose zeroth component has the native integer value `2`.

For the represented functor `Hom(ZMod 2,-)`, the identity Ext-zero class is
nonzero and has order two. Its derived class has the same properties. The
actual quotient `Z -> ZMod 2` is epic, but its image under this Hom functor is
not epic. These cases exercise an additive represented functor that does
not preserve epimorphisms, as well as actual coefficient-map naturality.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace DerivedHomComparisonAbelianGroups

abbrev Ab := AddCommGrpCat.{0}

local instance : HasExt.{0} Ab := hasExt_of_enoughInjectives Ab

abbrev IntegerRepresenter : Ab := AddCommGrpCat.of (ULift.{0} ℤ)

abbrev IntegerObject : Ab := AddCommGrpCat.of ℤ

/-- Native integer evaluation is the actual ordinary additive Hom representation. -/
def integerHomEquiv (Q : Ab) : (IntegerRepresenter ⟶ Q) ≃+ Q :=
  AddCommGrpCat.uliftZMultiplesAddEquiv Q

theorem integerHomEquiv_naturality {Q Q' : Ab} (f : Q ⟶ Q')
    (g : IntegerRepresenter ⟶ Q) :
    integerHomEquiv Q' (g ≫ f) = f (integerHomEquiv Q g) := rfl

/-- The integer case uses the original general natural-isomorphism constructor. -/
def integerComparisonIso (n : ℕ) :
    Abelian.extFunctorObj.{0, 0, 1} IntegerRepresenter n ≅ (𝟭 Ab).rightDerived n :=
  Abelian.derivedHomIsoOfHomEquiv IntegerRepresenter (𝟭 Ab) integerHomEquiv
    (fun f g => integerHomEquiv_naturality f g) n

def twoHom : IntegerRepresenter ⟶ IntegerObject :=
  (integerHomEquiv IntegerObject).symm 2

def twoClass : Abelian.Ext.{0} IntegerRepresenter IntegerObject 0 :=
  Abelian.Ext.mk₀ twoHom

theorem twoHom_value : integerHomEquiv IntegerObject twoHom = 2 :=
  (integerHomEquiv IntegerObject).apply_symm_apply 2

/-- The original integer Ext-zero class is nonzero. -/
theorem twoClass_ne_zero : twoClass ≠ 0 := by
  intro h
  have hf : twoHom = 0 := (Abelian.Ext.mk₀_eq_zero_iff twoHom).1 h
  have hv := congrArg (integerHomEquiv IntegerObject) hf
  rw [twoHom_value, (integerHomEquiv IntegerObject).map_zero] at hv
  norm_num at hv

/-- The raw derived comparison has the actual value two after the native zeroth-derived chart. -/
theorem integerComparison_two_value :
    (𝟭 Ab).rightDerivedZeroIsoSelf.hom.app IntegerObject
      ((integerComparisonIso 0).hom.app IntegerObject twoClass) = 2 := by
  have h := Abelian.derivedHomIsoOfHomEquiv_zero_apply IntegerRepresenter (𝟭 Ab)
    integerHomEquiv (fun f g => integerHomEquiv_naturality f g) IntegerObject twoClass
  have hf : Abelian.Ext.addEquiv₀ twoClass = twoHom :=
    Abelian.Ext.addEquiv₀.apply_symm_apply twoHom
  rw [hf] at h
  exact h.trans twoHom_value

/-- The actual derived image is nonzero, independently of its chosen representative. -/
theorem integerComparison_two_ne_zero :
    (integerComparisonIso 0).hom.app IntegerObject twoClass ≠ 0 := by
  intro h
  have hv := congrArg ((𝟭 Ab).rightDerivedZeroIsoSelf.hom.app IntegerObject) h
  rw [integerComparison_two_value, map_zero] at hv
  norm_num at hv

abbrev TwoObject : Ab := AddCommGrpCat.of (ZMod 2)

def reduction : IntegerObject ⟶ TwoObject :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))

/-- The actual coefficient quotient is epic. -/
theorem reduction_epi : Epi reduction :=
  (AddCommGrpCat.epi_iff_surjective reduction).2 ZMod.intCast_surjective

/-- Naturality retains the original coefficient quotient on the nonzero integer input. -/
theorem integerComparison_reduction_naturality :
    (integerComparisonIso 0).hom.app TwoObject
        (twoClass.comp (Abelian.Ext.mk₀ reduction) (add_zero 0)) =
      ((𝟭 Ab).rightDerived 0).map reduction
        ((integerComparisonIso 0).hom.app IntegerObject twoClass) :=
  ConcreteCategory.congr_hom ((integerComparisonIso 0).hom.naturality reduction) twoClass

/-- Its coefficient image is zero because the original map takes one to two modulo two. -/
theorem twoClass_reduction_eq_zero :
    twoClass.comp (Abelian.Ext.mk₀ reduction) (add_zero 0) = 0 := by
  have h : twoHom ≫ reduction = 0 := by
    apply (integerHomEquiv TwoObject).injective
    rw [integerHomEquiv_naturality, twoHom_value, (integerHomEquiv TwoObject).map_zero]
    change (2 : ZMod 2) = 0
    decide
  rw [twoClass, Abelian.Ext.mk₀_comp_mk₀, h, Abelian.Ext.mk₀_zero]

/-- The native derived coefficient map has the same zero image. -/
theorem integerComparison_reduction_value :
    ((𝟭 Ab).rightDerived 0).map reduction
      ((integerComparisonIso 0).hom.app IntegerObject twoClass) = 0 := by
  rw [← integerComparison_reduction_naturality, twoClass_reduction_eq_zero, map_zero]

/-- This represented additive functor is used without an exactness assumption. -/
def torsionHomFunctor : Ab ⥤ Ab := preadditiveCoyoneda.obj (op TwoObject)

instance torsionHomFunctor_additive : torsionHomFunctor.Additive := by
  dsimp [torsionHomFunctor]
  infer_instance

def torsionHomEquiv (Q : Ab) : (TwoObject ⟶ Q) ≃+ torsionHomFunctor.obj Q :=
  AddEquiv.refl _

theorem torsionHomEquiv_naturality {Q Q' : Ab} (f : Q ⟶ Q') (g : TwoObject ⟶ Q) :
    torsionHomEquiv Q' (g ≫ f) = torsionHomFunctor.map f (torsionHomEquiv Q g) := rfl

def torsionComparison (Q : Ab) (n : ℕ) :
    Abelian.Ext.{0} TwoObject Q n ≃+ (torsionHomFunctor.rightDerived n).obj Q :=
  Abelian.derivedHomAddEquivOfHomEquiv TwoObject torsionHomFunctor torsionHomEquiv
    (fun f g => torsionHomEquiv_naturality f g) Q n

def identityClass : Abelian.Ext.{0} TwoObject TwoObject 0 :=
  Abelian.Ext.mk₀ (𝟙 TwoObject)

/-- The two-torsion source class is an actual nonzero identity class. -/
theorem identityClass_ne_zero : identityClass ≠ 0 := by
  intro h
  have hi : 𝟙 TwoObject = 0 := (Abelian.Ext.mk₀_eq_zero_iff (𝟙 TwoObject)).1 h
  have h1 := congrArg (fun f : TwoObject ⟶ TwoObject => f 1) hi
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- Its additive order is two, verified on the actual endomorphism before taking Ext. -/
theorem identityClass_add_self : identityClass + identityClass = 0 := by
  have hi : (𝟙 TwoObject) + (𝟙 TwoObject) = 0 := by
    apply AddCommGrpCat.ext
    intro x
    change x + x = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [identityClass, ← Abelian.Ext.mk₀_add, hi, Abelian.Ext.mk₀_zero]

def derivedIdentityClass : (torsionHomFunctor.rightDerived 0).obj TwoObject :=
  torsionComparison TwoObject 0 identityClass

theorem derivedIdentityClass_ne_zero : derivedIdentityClass ≠ 0 := by
  intro h
  exact identityClass_ne_zero ((torsionComparison TwoObject 0).map_eq_zero_iff.1 h)

theorem derivedIdentityClass_add_self : derivedIdentityClass + derivedIdentityClass = 0 := by
  change torsionComparison TwoObject 0 identityClass +
    torsionComparison TwoObject 0 identityClass = 0
  rw [← map_add, identityClass_add_self, map_zero]

/-- The actual Hom map on the epic quotient fails to hit the identity of the coefficient group. -/
theorem torsionHom_reduction_not_surjective :
    ¬ Function.Surjective (torsionHomFunctor.map reduction) := by
  intro h
  obtain ⟨f, hf⟩ := h (𝟙 TwoObject)
  have hf1 := congrArg (fun g : TwoObject ⟶ TwoObject => g 1) hf
  change reduction (f 1) = (1 : ZMod 2) at hf1
  have hadd : f 1 + f 1 = (0 : ℤ) := by
    calc
      _ = f ((1 : ZMod 2) + 1) := (f.hom.map_add 1 1).symm
      _ = f 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
      _ = 0 := f.hom.map_zero
  have hz : f 1 = (0 : ℤ) := by omega
  rw [hz, map_zero] at hf1
  exact zero_ne_one hf1

/-- This is a concrete failure to preserve an epimorphism, using the original coefficient map. -/
theorem torsionHom_reduction_not_epi : ¬ Epi (torsionHomFunctor.map reduction) := by
  intro h
  exact torsionHom_reduction_not_surjective
    ((AddCommGrpCat.epi_iff_surjective (torsionHomFunctor.map reduction)).1 h)

/-- The generalized positive quotient chart retains actual resolution classes for this functor. -/
theorem torsion_positive_quotient_class (Q : Ab) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles torsionHomFunctor Q n) :
    Abelian.resolvedPositiveDerivedQuotientEquiv TwoObject torsionHomFunctor torsionHomEquiv
      (fun f g => torsionHomEquiv_naturality f g) Q n (QuotientAddGroup.mk z) =
        Abelian.resolvedPositiveCycleClass torsionHomFunctor Q n z :=
  Abelian.resolvedPositiveDerivedQuotientEquiv_mk TwoObject torsionHomFunctor torsionHomEquiv
    (fun f g => torsionHomEquiv_naturality f g) Q n z

end DerivedHomComparisonAbelianGroups

section CanonicalCompositionCoimport

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The original resolution-class formula uses the canonical law under both module imports. -/
example (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    (P : C ⥤ E) [P.Additive] (α : P ⟶ F ⋙ U) (X : C) (n : ℕ) :
    let R := injectiveResolution X
    (R.isoRightDerivedObj P n).inv ≫ (NatTrans.rightDerived α n).app X ≫
        (F.rightDerivedCompIso U n).hom.app X =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (.up ℕ)).app R.cocomplex) n ≫
        (Functor.mapHomologicalComplexHomologyIso U (.up ℕ) n).hom.app
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex) ≫
          U.map (R.isoRightDerivedObj F n).inv :=
  Functor.rightDerivedCompIso_hom_naturality_functor F U P α X n

end CanonicalCompositionCoimport
