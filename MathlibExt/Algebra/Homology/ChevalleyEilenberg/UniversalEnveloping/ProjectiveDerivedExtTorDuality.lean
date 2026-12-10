/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveExtTorNaturality

/-!
# Native derived Hom as the ground dual of balanced Tor

The actual projective CE cohomology comparisons to derived-category Ext
and right-derived linear Hom combine with the ground-injective Ext–Tor
comparison. Their right coefficient maps are contravariant by actual
Hom-coefficient precomposition, and their injective ground target maps
are covariant by actual postcomposition.

All three native endpoints use the same signed CE maps and the same
canonical Tor functional. The constructions require no free Lie-module
hypothesis, enveloping target action, coefficient projectivity, flatness
or supplied comparison.
-/

@[expose] public section
noncomputable section

universe u v w z

open CategoryTheory Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable (N : ModuleCat.{max u v w z} Uᵐᵒᵖ)
  (I : ModuleCat.{max u v w z} R) [Injective I]

local notation "M" => ModuleCat.BalancedTensor.rightCoefficientHom R U N I

/-- Derived-category enveloping Ext is the actual ground-linear dual
of canonical balanced Tor for the arbitrary right coefficient module. -/
def projectiveDerivedExtIsoTorHom (n : ℕ) :
    ModuleCat.of R (Abelian.Ext (liftedEnvelopingTrivial.{u, v, max u v w z} R L)
      (liftedLeftCoefficient R L M) n) ≅
        ModuleCat.of R (projectiveDualityTor R L N n →ₗ[R] I) :=
  (leftCoefficientHomologyIsoDerivedExtOfProjective R L M n).symm ≪≫
    projectiveCoefficientCohomologyIsoTorHom R L N I n

/-- Right-derived linear Hom in the left coefficient variable has the
same ground-linear Tor dual with the actual lifted first object. -/
def projectiveRightDerivedIsoTorHom (n : ℕ) :
    ((((linearCoyoneda R (ModuleCat.{max u v w z} U)).obj
      (op (liftedEnvelopingTrivial.{u, v, max u v w z} R L))).rightDerived n).obj
        (liftedLeftCoefficient R L M)) ≅
      ModuleCat.of R (projectiveDualityTor R L N n →ₗ[R] I) :=
  (leftCoefficientHomologyIsoRightDerivedOfProjective R L M n).symm ≪≫
    projectiveCoefficientCohomologyIsoTorHom R L N I n

private theorem conjugateNaturality {C : Type*} [Category* C]
    {A B D A' B' D' : C} (i : A ≅ B) (i' : A' ≅ B') (j : A ≅ D) (j' : A' ≅ D')
    (a : A' ⟶ A) (b : B' ⟶ B) (d : D' ⟶ D)
    (hi : a ≫ i.hom = i'.hom ≫ b) (hj : a ≫ j.hom = j'.hom ≫ d) :
    b ≫ (i.symm ≪≫ j).hom = (i'.symm ≪≫ j').hom ≫ d := by
  apply (cancel_epi i'.hom).1
  change i'.hom ≫ (b ≫ (i.inv ≫ j.hom)) = i'.hom ≫ ((i'.inv ≫ j'.hom) ≫ d)
  rw [← Category.assoc i'.hom b, ← hi, Category.assoc a,
    Iso.hom_inv_id_assoc, ← Category.assoc, Iso.hom_inv_id_assoc]
  exact hj

/-- Derived-category Ext reverses an actual right coefficient map by
precomposition with its independently defined native Tor map. -/
@[reassoc]
theorem projectiveDerivedExtIsoTorHom_naturality_coefficient
    {N' : ModuleCat.{max u v w z} Uᵐᵒᵖ} (g : N ⟶ N') (n : ℕ) :
    (projectiveLeftDerivedExtFunctor R L n).map
        (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I) ≫
      (projectiveDerivedExtIsoTorHom R L N I n).hom =
    (projectiveDerivedExtIsoTorHom R L N' I n).hom ≫ projectiveTorHomPrecomp R L I g n := by
  let h := ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I
  have hi := (projectiveLeftCohomologyIsoDerivedExt R L n).hom.naturality h
  change HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L h) n ≫
      (leftCoefficientHomologyIsoDerivedExtOfProjective R L M n).hom =
    (leftCoefficientHomologyIsoDerivedExtOfProjective R L
      (ModuleCat.BalancedTensor.rightCoefficientHom R U N' I) n).hom ≫
        (projectiveLeftDerivedExtFunctor R L n).map h at hi
  exact conjugateNaturality _ _ _ _ _ _ _ hi
    (projectiveCoefficientCohomologyIsoTorHom_naturality R L I g n)

/-- Native right-derived linear Hom has the same actual right
coefficient variance and canonical Tor precomposition. -/
@[reassoc]
theorem projectiveRightDerivedIsoTorHom_naturality_coefficient
    {N' : ModuleCat.{max u v w z} Uᵐᵒᵖ} (g : N ⟶ N') (n : ℕ) :
    (projectiveLeftRightDerivedFunctor R L n).map
        (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I) ≫
      (projectiveRightDerivedIsoTorHom R L N I n).hom =
    (projectiveRightDerivedIsoTorHom R L N' I n).hom ≫ projectiveTorHomPrecomp R L I g n := by
  let h := ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I
  have hi := (projectiveLeftCohomologyIsoRightDerived R L n).hom.naturality h
  change HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L h) n ≫
      (leftCoefficientHomologyIsoRightDerivedOfProjective R L M n).hom =
    (leftCoefficientHomologyIsoRightDerivedOfProjective R L
      (ModuleCat.BalancedTensor.rightCoefficientHom R U N' I) n).hom ≫
        (projectiveLeftRightDerivedFunctor R L n).map h at hi
  exact conjugateNaturality _ _ _ _ _ _ _ hi
    (projectiveCoefficientCohomologyIsoTorHom_naturality R L I g n)

/-- Derived-category Ext is covariant in the injective ground target
through the original coefficient postcomposition map. -/
@[reassoc]
theorem projectiveDerivedExtIsoTorHom_naturality_target
    {I' : ModuleCat.{max u v w z} R} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    (projectiveLeftDerivedExtFunctor R L n).map
        (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h) ≫
      (projectiveDerivedExtIsoTorHom R L N I' n).hom =
    (projectiveDerivedExtIsoTorHom R L N I n).hom ≫ projectiveTorHomPostcomp R L I N h n := by
  let g := ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h
  have hi := (projectiveLeftCohomologyIsoDerivedExt R L n).hom.naturality g
  change HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L g) n ≫
      (leftCoefficientHomologyIsoDerivedExtOfProjective R L
        (ModuleCat.BalancedTensor.rightCoefficientHom R U N I') n).hom =
    (leftCoefficientHomologyIsoDerivedExtOfProjective R L M n).hom ≫
        (projectiveLeftDerivedExtFunctor R L n).map g at hi
  exact conjugateNaturality _ _ _ _ _ _ _ hi
    (projectiveCoefficientCohomologyIsoTorHom_naturality_target R L I N h n)

/-- Native right-derived linear Hom is also covariant in the injective
ground target through the same original coefficient map. -/
@[reassoc]
theorem projectiveRightDerivedIsoTorHom_naturality_target
    {I' : ModuleCat.{max u v w z} R} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    (projectiveLeftRightDerivedFunctor R L n).map
        (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h) ≫
      (projectiveRightDerivedIsoTorHom R L N I' n).hom =
    (projectiveRightDerivedIsoTorHom R L N I n).hom ≫ projectiveTorHomPostcomp R L I N h n := by
  let g := ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h
  have hi := (projectiveLeftCohomologyIsoRightDerived R L n).hom.naturality g
  change HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L g) n ≫
      (leftCoefficientHomologyIsoRightDerivedOfProjective R L
        (ModuleCat.BalancedTensor.rightCoefficientHom R U N I') n).hom =
    (leftCoefficientHomologyIsoRightDerivedOfProjective R L M n).hom ≫
        (projectiveLeftRightDerivedFunctor R L n).map g at hi
  exact conjugateNaturality _ _ _ _ _ _ _ hi
    (projectiveCoefficientCohomologyIsoTorHom_naturality_target R L I N h n)

end ChevalleyEilenberg
