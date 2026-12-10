/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundResolutionCoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedFirstVariable

/-!
# Arbitrary-left-module derived Ext and ground-linear Tor duality

Derived-category Ext and native right-derived linear Hom have the same
ground-linear Tor dual as first-variable native Ext. The left algebra
module is arbitrary. The right module is arbitrary, and the target is
injective only over the ground ring. Its Hom coefficient module need not
be injective over the algebra.

The native endpoint comparisons are composed with the resolution-independent
tensor–Hom comparison. Both coefficient variances are actual native maps:
right coefficients act by Hom precomposition and ground targets act by
postcomposition. No desired endpoint comparison is an input.
-/

@[expose] public section
noncomputable section

universe uk uA v

open CategoryTheory CategoryTheory.Limits Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ) (I : ModuleCat.{max uk uA v} k) [Injective I]
  (X : ModuleCat.{max uk uA v} A)

local instance groundDerivedTensor_additive (Q : ModuleCat.{max uk uA v} Aᵐᵒᵖ) :
    (functor k A Q : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k).Additive :=
  additive k A Q

/-- Native derived-category Ext for an arbitrary left module is ground
Hom from its actual balanced Tor with the arbitrary right coefficient. -/
def groundDerivedExtIsoTorHom (n : ℕ) :
    ModuleCat.of k (Abelian.Ext X (rightCoefficientHom k A N I) n) ≅
      ModuleCat.of k (((functor k A N).leftDerived n).obj X →ₗ[k] I) :=
  ((Abelian.firstVariableLinearExtIso k X n).app (rightCoefficientHom k A N I)).symm ≪≫
    (groundExtTorHomNatIso k A N I n).app (op X)

/-- Native right-derived linear Hom in the coefficient variable has
the same actual balanced Tor dual for every left module. -/
def groundRightDerivedIsoTorHom (n : ℕ) :
    ((((linearCoyoneda k (ModuleCat.{max uk uA v} A)).obj (op X)).rightDerived n).obj
      (rightCoefficientHom k A N I)) ≅
        ModuleCat.of k (((functor k A N).leftDerived n).obj X →ₗ[k] I) :=
  (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt k X n).app
      (rightCoefficientHom k A N I) ≪≫
    (groundExtTorHomNatIso k A N I n).app (op X)

private theorem transportNaturality {C : Type*} [Category* C]
    {B D T B' D' T' : C} (i : B ≅ D) (i' : B' ≅ D') (j : B ≅ T) (j' : B' ≅ T')
    (b : B' ⟶ B) (d : D' ⟶ D) (t : T' ⟶ T)
    (hi : b ≫ i.hom = i'.hom ≫ d) (hj : b ≫ j.hom = j'.hom ≫ t) :
    d ≫ (i.symm ≪≫ j).hom = (i'.symm ≪≫ j').hom ≫ t := by
  apply (cancel_epi i'.hom).1
  change i'.hom ≫ (d ≫ (i.inv ≫ j.hom)) = i'.hom ≫ ((i'.inv ≫ j'.hom) ≫ t)
  rw [← Category.assoc i'.hom d, ← hi, Category.assoc b, Iso.hom_inv_id_assoc,
    ← Category.assoc, Iso.hom_inv_id_assoc]
  exact hj

/-- Derived-category Ext reverses an original right coefficient map by
the actual native balanced Tor coefficient map. -/
@[reassoc] theorem groundDerivedExtIsoTorHom_naturality_coefficient
    {N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ} (g : N ⟶ N') (n : ℕ) :
    (Abelian.linearExtFunctorObj k X n).map (rightCoefficientHomPrecomp k A g I) ≫
        (groundDerivedExtIsoTorHom k A N I X n).hom =
      (groundDerivedExtIsoTorHom k A N' I X n).hom ≫ groundTorHomCoefficientMap k A I g X n := by
  let a := rightCoefficientHomPrecomp k A g I
  have hE := (Abelian.firstVariableLinearExtIso k X n).hom.naturality a
  have hT := groundResolutionExtIsoTorHom_naturality_coefficient k A I
    (projectiveResolution X) g n
  exact transportNaturality _ _ _ _ _ _ _ hE hT

/-- Right-derived linear Hom has the actual contravariant right
coefficient map, under the same native Tor precomposition. -/
@[reassoc] theorem groundRightDerivedIsoTorHom_naturality_coefficient
    {N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ} (g : N ⟶ N') (n : ℕ) :
    (((linearCoyoneda k (ModuleCat.{max uk uA v} A)).obj (op X)).rightDerived n).map
        (rightCoefficientHomPrecomp k A g I) ≫
      (groundRightDerivedIsoTorHom k A N I X n).hom =
    (groundRightDerivedIsoTorHom k A N' I X n).hom ≫ groundTorHomCoefficientMap k A I g X n := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc,
    (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt k X n).hom.naturality]
  rw [Category.assoc]
  exact congrArg
    (fun q => (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt k X n).hom.app
      (rightCoefficientHom k A N' I) ≫ q)
    (groundResolutionExtIsoTorHom_naturality_coefficient k A I (projectiveResolution X) g n)

/-- Derived-category Ext is covariant in an injective ground target by
actual coefficient postcomposition on the Tor functional. -/
@[reassoc] theorem groundDerivedExtIsoTorHom_naturality_target
    {I' : ModuleCat.{max uk uA v} k} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    (Abelian.linearExtFunctorObj k X n).map (rightCoefficientHomPostcomp k A N h) ≫
        (groundDerivedExtIsoTorHom k A N I' X n).hom =
      (groundDerivedExtIsoTorHom k A N I X n).hom ≫ groundTorHomTargetMap k A I N h X n := by
  let a := rightCoefficientHomPostcomp k A N h
  have hE := (Abelian.firstVariableLinearExtIso k X n).hom.naturality a
  have hT := groundResolutionExtIsoTorHom_naturality_target k A I
    (projectiveResolution X) N h n
  exact transportNaturality _ _ _ _ _ _ _ hE hT

/-- Native right-derived Hom is covariant in the ground target through
the original coefficient postcomposition map. -/
@[reassoc] theorem groundRightDerivedIsoTorHom_naturality_target
    {I' : ModuleCat.{max uk uA v} k} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    (((linearCoyoneda k (ModuleCat.{max uk uA v} A)).obj (op X)).rightDerived n).map
        (rightCoefficientHomPostcomp k A N h) ≫
      (groundRightDerivedIsoTorHom k A N I' X n).hom =
    (groundRightDerivedIsoTorHom k A N I X n).hom ≫ groundTorHomTargetMap k A I N h X n := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc,
    (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt k X n).hom.naturality]
  rw [Category.assoc]
  exact congrArg
    (fun q => (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt k X n).hom.app
      (rightCoefficientHom k A N I) ≫ q)
    (groundResolutionExtIsoTorHom_naturality_target k A I (projectiveResolution X) N h n)

end ModuleCat.BalancedTensor
