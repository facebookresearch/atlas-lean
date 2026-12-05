/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.RightDerivedExtZero
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso

/-!
# Right-derived functors represented in a small coefficient universe

An actual natural isomorphism from small degree-zero Ext to an additive
functor transports its right-derived functors to higher Ext. The raw
class formula uses the native resolution kernel, homology projection,
coefficient map and resolution comparison before the resulting Ext
comparison is applied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasInjectiveResolutions C] (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
  (e : extFunctorObj.{w} Z 0 ≅ G)

/-- A natural additive Hom representation gives an actual natural
isomorphism from small degree-zero Ext, without identifying the Hom
universe with the coefficient universe. -/
def extZeroRepresentedIso
    (α : ∀ Y : C, (Z ⟶ Y) ≃+ G.obj Y)
    (hα : ∀ {Y Y' : C} (f : Z ⟶ Y) (g : Y ⟶ Y'),
      α Y' (f ≫ g) = G.map g (α Y f)) : extFunctorObj.{w} Z 0 ≅ G :=
  NatIso.ofComponents
    (fun Y ↦ (Ext.addEquiv₀.trans (α Y)).toAddCommGrpIso)
    (fun {Y Y'} g ↦ by
      ext x
      change α Y' (Ext.addEquiv₀ (x.comp (Ext.mk₀ g) (add_zero 0))) =
        G.map g (α Y (Ext.addEquiv₀ x))
      rw [ExtZeroResolution.addEquiv₀_postcomp]
      exact hα _ _)

/-- Higher Ext computes the right-derived functors of an actual small
represented additive functor, independently of the category's Hom
universe. -/
def rightDerivedRepresentedIso (n : ℕ) : G.rightDerived n ≅ extFunctorObj.{w} Z n :=
  (CategoryTheory.NatIso.rightDerived e n).symm ≪≫ rightDerivedExtZeroIso.{w} Z n

/-- A literal cocycle in a supplied injective resolution gives a class
through its actual kernel, homology projection and coefficient map. -/
def representedResolutionClassOfResolution {Y : C} (I : InjectiveResolution Y)
    (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) : (G.rightDerived n).obj Y :=
  let K := ExtZeroResolution.mappedCocomplex.{w} Z I
  let x := ExtZeroResolution.cycleOfHom.{w} Z I n f hf
  (I.isoRightDerivedObj G n).inv
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{w} (ComplexShape.up ℕ) n).map
      ((e.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex)
      ((K.sc n).homologyπ ((K.sc n).abCyclesIso.inv x)))

/-- The canonical comparison reads the actual class from any supplied
injective resolution at the original coefficient universe. -/
theorem rightDerivedRepresentedIso_inv_extMk_of_resolution {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    (rightDerivedRepresentedIso.{w} Z G e n).inv.app Y (I.extMk f (n + 1) rfl hf) =
      representedResolutionClassOfResolution.{w} Z G e I n f hf := by
  let K := ExtZeroResolution.mappedCocomplex.{w} Z I
  let x := ExtZeroResolution.cycleOfHom.{w} Z I n f hf
  change (CategoryTheory.NatIso.rightDerived e n).hom.app Y
    ((rightDerivedExtZeroIso.{w} Z n).inv.app Y (I.extMk f (n + 1) rfl hf)) = _
  rw [show (rightDerivedExtZeroIso.{w} Z n).inv.app Y =
      (ExtZeroResolution.rightDerivedObjIso.{w} Z I n).inv from
    congrArg Iso.inv (rightDerivedExtZeroIso_app_eq_resolution.{w} Z I n)]
  rw [ExtZeroResolution.rightDerivedObjIso_inv_extMk,
    ExtZeroResolution.homologyData_cyclesIso]
  exact ConcreteCategory.congr_hom
    (e.isoRightDerivedObj_inv_rightDerived_hom_app I n)
    ((K.sc n).homologyπ ((K.sc n).abCyclesIso.inv x))

/-- Applying the canonical comparison to the raw class from a supplied
resolution recovers its native Ext class in every degree. -/
theorem rightDerivedRepresentedIso_hom_resolutionClass_of_resolution {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    (rightDerivedRepresentedIso.{w} Z G e n).hom.app Y
        (representedResolutionClassOfResolution.{w} Z G e I n f hf) =
      I.extMk f (n + 1) rfl hf := by
  rw [← rightDerivedRepresentedIso_inv_extMk_of_resolution.{w} Z G e I n f hf]
  exact ConcreteCategory.congr_hom
    (rightDerivedRepresentedIso.{w} Z G e n).inv_hom_id_app Y
    (I.extMk f (n + 1) rfl hf)

/-- An actual lift of a coefficient morphism sends a raw represented
resolution class to the class of the corresponding lifted cocycle. -/
theorem representedResolutionClassOfResolution_naturality {Y Y' : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution Y') {g : Y ⟶ Y'}
    (φ : InjectiveResolution.Hom I J g) (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    (G.rightDerived n).map g
        (representedResolutionClassOfResolution.{w} Z G e I n f hf) =
      representedResolutionClassOfResolution.{w} Z G e J n (f ≫ φ.hom.f n)
        (by simp [reassoc_of% hf]) := by
  have h := ConcreteCategory.congr_hom
    (rightDerivedRepresentedIso.{w} Z G e n).inv.naturality g
    (I.extMk f (n + 1) rfl hf)
  change (rightDerivedRepresentedIso.{w} Z G e n).inv.app Y'
      ((I.extMk f (n + 1) rfl hf).comp (Ext.mk₀ g) (add_zero n)) =
    (G.rightDerived n).map g
      ((rightDerivedRepresentedIso.{w} Z G e n).inv.app Y
        (I.extMk f (n + 1) rfl hf)) at h
  rw [I.extMk_comp_mk₀ f (n + 1) rfl hf φ,
    rightDerivedRepresentedIso_inv_extMk_of_resolution,
    rightDerivedRepresentedIso_inv_extMk_of_resolution] at h
  exact h.symm

/-- A literal resolution cocycle gives a class in the represented
right-derived functor through native kernel and homology maps. -/
def representedResolutionClass {Y : C} (n : ℕ)
    (f : Z ⟶ (injectiveResolution Y).cocomplex.X n)
    (hf : f ≫ (injectiveResolution Y).cocomplex.d n (n + 1) = 0) :
    (G.rightDerived n).obj Y :=
  (let I := injectiveResolution Y
   let K := ExtZeroResolution.mappedCocomplex.{w} Z I
   let x := ExtZeroResolution.cycleOfHom.{w} Z I n f hf
   (I.isoRightDerivedObj G n).inv
     ((HomologicalComplex.homologyFunctor AddCommGrpCat.{w} (ComplexShape.up ℕ) n).map
       ((e.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex)
       ((K.sc n).homologyπ ((K.sc n).abCyclesIso.inv x))))

/-- The inverse comparison sends the native Ext class of a supplied
resolution cocycle to that same independently formed raw class. -/
theorem rightDerivedRepresentedIso_inv_extMk {Y : C} (n : ℕ)
    (f : Z ⟶ (injectiveResolution Y).cocomplex.X n)
    (hf : f ≫ (injectiveResolution Y).cocomplex.d n (n + 1) = 0) :
    (rightDerivedRepresentedIso.{w} Z G e n).inv.app Y
        ((injectiveResolution Y).extMk f (n + 1) rfl hf) =
      representedResolutionClass.{w} Z G e n f hf := by
  let I := injectiveResolution Y
  let K := ExtZeroResolution.mappedCocomplex.{w} Z I
  let x := ExtZeroResolution.cycleOfHom.{w} Z I n f hf
  change (CategoryTheory.NatIso.rightDerived e n).hom.app Y
      ((ExtZeroResolution.rightDerivedObjIso.{w} Z I n).inv
        (I.extMk f (n + 1) rfl hf)) = _
  rw [ExtZeroResolution.rightDerivedObjIso_inv_extMk,
    ExtZeroResolution.homologyData_cyclesIso]
  exact ConcreteCategory.congr_hom
    (e.isoRightDerivedObj_inv_rightDerived_hom_app I n)
    ((K.sc n).homologyπ ((K.sc n).abCyclesIso.inv x))

/-- Applying the comparison to the raw represented class recovers the
native Ext class, in every degree. -/
theorem rightDerivedRepresentedIso_hom_resolutionClass {Y : C} (n : ℕ)
    (f : Z ⟶ (injectiveResolution Y).cocomplex.X n)
    (hf : f ≫ (injectiveResolution Y).cocomplex.d n (n + 1) = 0) :
    (rightDerivedRepresentedIso.{w} Z G e n).hom.app Y
        (representedResolutionClass.{w} Z G e n f hf) =
      (injectiveResolution Y).extMk f (n + 1) rfl hf := by
  rw [← rightDerivedRepresentedIso_inv_extMk.{w} Z G e n f hf]
  exact ConcreteCategory.congr_hom
    (rightDerivedRepresentedIso.{w} Z G e n).inv_hom_id_app Y
    ((injectiveResolution Y).extMk f (n + 1) rfl hf)

end CategoryTheory.Abelian
