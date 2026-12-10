/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveDerivedComparison
public import MathlibExt.Algebra.Homology.Linear

/-!
# Coefficient naturality for projective enveloping Ext comparisons

For a projective underlying Lie module, the lifted genuine CE resolution
gives a cochain functor on arbitrary left enveloping modules. A coefficient
map acts by actual postcomposition on exterior cochains. Its identity,
composition, additive and ground-linear laws follow from that formula.

The native projective-resolution Ext comparison is natural in the second
variable. Combining it with the existing lift and tensor–Hom coordinates
gives natural isomorphisms from exterior cohomology to linear Ext,
derived-category Ext and right-derived linear Hom. The coefficient carrier
universe is independent of the ground ring and Lie-module universes.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable {M N P : ModuleCat.{w} U}

/-- Postcompose cochains of the lifted genuine projective resolution with
the lifted coefficient morphism. This is the existing native Yoneda map. -/
def projectiveLiftedCoefficientMap (g : M ⟶ N) :
    liftedEnvelopingHomComplexOfProjective R L M ⟶
      liftedEnvelopingHomComplexOfProjective R L N :=
  (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L).linearYonedaCoefficientMap R
    ((ModuleCat.uliftFunctor.{max u v, w} U).map g)

/-- The lifted coefficient map is positive postcomposition, without a
degree sign or any condition on the coefficient modules. -/
@[simp]
theorem projectiveLiftedCoefficientMap_f_apply (g : M ⟶ N) (n : ℕ)
    (f : (liftedEnvelopingHomComplexOfProjective R L M).X n) :
    ((projectiveLiftedCoefficientMap R L g).f n).hom f =
      f ≫ (ModuleCat.uliftFunctor.{max u v, w} U).map g := rfl

/-- Removing the two carrier lifts identifies lifted postcomposition with
ordinary enveloping-linear postcomposition. -/
theorem projectiveLiftedCoefficientMap_coordinates (g : M ⟶ N) (n : ℕ)
    (f : (liftedEnvelopingHomComplexOfProjective R L M).X n) :
    liftedEnvelopingHomCoordinates R L N n
        (((projectiveLiftedCoefficientMap R L g).f n).hom f) =
      g.hom.comp (liftedEnvelopingHomCoordinates R L M n f) := by
  apply LinearMap.ext
  intro z
  rfl

/-- The actual coefficient map on exterior cochains, obtained from the
lifted Yoneda map through the native tensor–Hom comparison. -/
def projectiveCoefficientCochainMap (g : M ⟶ N) :
    leftCoefficientCochainComplex R L M ⟶ leftCoefficientCochainComplex R L N :=
  (projectiveEnvelopingCochainIso R L M).inv ≫
    projectiveLiftedCoefficientMap R L g ≫
      (projectiveEnvelopingCochainIso R L N).hom

/-- Degreewise exterior cochains are postcomposed with the coefficient
map restricted to the ground ring. -/
theorem projectiveCoefficientCochainMap_f_apply (g : M ⟶ N) (n : ℕ)
    (f : (leftCoefficientCochainComplex R L M).X n) :
    ((projectiveCoefficientCochainMap R L g).f n).hom f =
      (((ModuleCat.restrictScalars (algebraMap R U)).map g).hom).comp f := by
  change envelopingHomCoordinates R L N n
      (liftedEnvelopingHomCoordinates R L N n
        (((projectiveLiftedCoefficientMap R L g).f n).hom
          ((liftedEnvelopingHomCoordinates R L M n).symm
            ((envelopingHomCoordinates R L M n).symm f)))) = _
  rw [projectiveLiftedCoefficientMap_coordinates, LinearEquiv.apply_symm_apply]
  simpa only [LinearEquiv.apply_symm_apply] using
    envelopingHomCoordinates_naturality R L g n
      ((envelopingHomCoordinates R L M n).symm f)

/-- Evaluation makes coefficient postcomposition explicit on every
exterior input in every degree. -/
@[simp]
theorem projectiveCoefficientCochainMap_f_apply_value (g : M ⟶ N) (n : ℕ)
    (f : (leftCoefficientCochainComplex R L M).X n) (x : ⋀[R]^n L) :
    (((projectiveCoefficientCochainMap R L g).f n).hom f) x = g.hom (f x) := by
  rw [projectiveCoefficientCochainMap_f_apply]
  rfl

/-- Coefficient identities induce cochain identities. -/
@[simp]
theorem projectiveCoefficientCochainMap_id :
    projectiveCoefficientCochainMap R L (𝟙 M) =
      𝟙 (leftCoefficientCochainComplex R L M) := by
  apply HomologicalComplex.Hom.ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change (((projectiveCoefficientCochainMap R L (𝟙 M)).f n).hom f) x = f x
  rw [projectiveCoefficientCochainMap_f_apply_value]
  rfl

/-- Coefficient composition induces cochain composition in the same
order, as positive postcomposition. -/
@[simp]
theorem projectiveCoefficientCochainMap_comp (g : M ⟶ N) (h : N ⟶ P) :
    projectiveCoefficientCochainMap R L (g ≫ h) =
      projectiveCoefficientCochainMap R L g ≫ projectiveCoefficientCochainMap R L h := by
  apply HomologicalComplex.Hom.ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change (((projectiveCoefficientCochainMap R L (g ≫ h)).f n).hom f) x =
    (((projectiveCoefficientCochainMap R L h).f n).hom
      (((projectiveCoefficientCochainMap R L g).f n).hom f)) x
  rw [projectiveCoefficientCochainMap_f_apply_value,
    projectiveCoefficientCochainMap_f_apply_value,
    projectiveCoefficientCochainMap_f_apply_value]
  rfl

/-- Addition of coefficient morphisms gives addition of cochain maps. -/
theorem projectiveCoefficientCochainMap_add (g h : M ⟶ N) :
    projectiveCoefficientCochainMap R L (g + h) =
      projectiveCoefficientCochainMap R L g + projectiveCoefficientCochainMap R L h := by
  apply HomologicalComplex.Hom.ext
  intro n
  apply ModuleCat.hom_ext
  ext f x
  change (((projectiveCoefficientCochainMap R L (g + h)).f n).hom f) x =
    (((projectiveCoefficientCochainMap R L g).f n).hom f) x +
      (((projectiveCoefficientCochainMap R L h).f n).hom f) x
  rw [projectiveCoefficientCochainMap_f_apply_value,
    projectiveCoefficientCochainMap_f_apply_value,
    projectiveCoefficientCochainMap_f_apply_value]
  rfl

/-- Ground scalar multiplication of a coefficient morphism is preserved. -/
theorem projectiveCoefficientCochainMap_smul (r : R) (g : M ⟶ N) :
    projectiveCoefficientCochainMap R L (r • g) =
      r • projectiveCoefficientCochainMap R L g := by
  apply HomologicalComplex.Hom.ext
  intro n
  apply ModuleCat.hom_ext
  ext f x
  change (((projectiveCoefficientCochainMap R L (r • g)).f n).hom f) x =
    r • (((projectiveCoefficientCochainMap R L g).f n).hom f) x
  rw [projectiveCoefficientCochainMap_f_apply_value,
    projectiveCoefficientCochainMap_f_apply_value]
  rfl

/-- Native exterior cochains as a functor of arbitrary left coefficients
for a projective Lie module. -/
def projectiveLeftCochainFunctor :
    ModuleCat.{w} U ⥤ CochainComplex (ModuleCat.{max u v w} R) ℕ where
  obj M := leftCoefficientCochainComplex R L M
  map g := projectiveCoefficientCochainMap R L g
  map_id _ := projectiveCoefficientCochainMap_id R L
  map_comp g h := projectiveCoefficientCochainMap_comp R L g h

instance projectiveLeftCochainFunctor_additive : (projectiveLeftCochainFunctor R L).Additive where
  map_add g h := projectiveCoefficientCochainMap_add R L g h

instance projectiveLeftCochainFunctor_linear : (projectiveLeftCochainFunctor R L).Linear R where
  map_smul g r := projectiveCoefficientCochainMap_smul R L r g

/-- The corresponding coefficient cohomology functor in degree `n`. -/
abbrev projectiveLeftCohomologyFunctor (n : ℕ) : ModuleCat.{w} U ⥤ ModuleCat.{max u v w} R :=
  projectiveLeftCochainFunctor R L ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n

/-- Linear Ext from the fixed lifted trivial module, evaluated on the
coefficient lift. The first variable is not made projective. -/
abbrev projectiveLeftExtFunctor (n : ℕ) : ModuleCat.{w} U ⥤ ModuleCat.{max u v w} R :=
  ModuleCat.uliftFunctor.{max u v, w} U ⋙
    ((_root_.Ext R (ModuleCat.{max u v w} U) n).obj (op (liftedEnvelopingTrivial.{u, v, w} R L)))

/-- Naturality of the native cochain comparison with respect to the
actual coefficient maps. -/
@[reassoc]
theorem projectiveEnvelopingCochainIso_naturality (g : M ⟶ N) :
    projectiveLiftedCoefficientMap R L g ≫ (projectiveEnvelopingCochainIso R L N).hom =
      (projectiveEnvelopingCochainIso R L M).hom ≫ projectiveCoefficientCochainMap R L g := by
  simp only [projectiveCoefficientCochainMap, Category.assoc, Iso.hom_inv_id_assoc]

/-- Applying native homology preserves that coefficient square. -/
@[reassoc]
theorem projectiveEnvelopingCochainIso_homology_naturality (g : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap (projectiveLiftedCoefficientMap R L g) n ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n).mapIso
          (projectiveEnvelopingCochainIso R L N)).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n).mapIso
        (projectiveEnvelopingCochainIso R L M)).hom ≫
          HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L g) n := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n
  change F.map (projectiveLiftedCoefficientMap R L g) ≫
    F.map (projectiveEnvelopingCochainIso R L N).hom =
      F.map (projectiveEnvelopingCochainIso R L M).hom ≫
        F.map (projectiveCoefficientCochainMap R L g)
  rw [← F.map_comp, ← F.map_comp, projectiveEnvelopingCochainIso_naturality]

/-- The projective Ext comparison is natural in every coefficient map.
The proof uses the native projective-resolution Ext square and the actual
lift/tensor–Hom coordinate square, without an assumed Ext isomorphism. -/
@[reassoc]
theorem leftCoefficientHomologyIsoExtOfProjective_naturality (g : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L g) n ≫
        (leftCoefficientHomologyIsoExtOfProjective R L N n).hom =
      (leftCoefficientHomologyIsoExtOfProjective R L M n).hom ≫
        (projectiveLeftExtFunctor R L n).map g := by
  let Q := liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n
  let g' := (ModuleCat.uliftFunctor.{max u v, w} U).map g
  have h : (projectiveLeftExtFunctor R L n).map g ≫
        (leftCoefficientHomologyIsoExtOfProjective R L N n).inv =
      (leftCoefficientHomologyIsoExtOfProjective R L M n).inv ≫
        HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L g) n := by
    change (((_root_.Ext R (ModuleCat.{max u v w} U) n).obj
        (op (liftedEnvelopingTrivial.{u, v, w} R L))).map g') ≫
          ((Q.isoExt (R := R) n (liftedLeftCoefficient R L N)).hom ≫
            (F.mapIso (projectiveEnvelopingCochainIso R L N)).hom) =
      ((Q.isoExt (R := R) n (liftedLeftCoefficient R L M)).hom ≫
          (F.mapIso (projectiveEnvelopingCochainIso R L M)).hom) ≫
        HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L g) n
    rw [← Category.assoc, Q.isoExt_naturality_coefficient R g' n, Category.assoc]
    change (Q.isoExt (R := R) n (liftedLeftCoefficient R L M)).hom ≫
        (HomologicalComplex.homologyMap (projectiveLiftedCoefficientMap R L g) n ≫
          (F.mapIso (projectiveEnvelopingCochainIso R L N)).hom) = _
    rw [projectiveEnvelopingCochainIso_homology_naturality, ← Category.assoc]
  have h' := congrArg (fun k =>
      (leftCoefficientHomologyIsoExtOfProjective R L M n).hom ≫ k ≫
        (leftCoefficientHomologyIsoExtOfProjective R L N n).hom) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Category.comp_id] using h'.symm

/-- The strengthened comparison as a natural isomorphism of coefficient
functors, rather than only an objectwise family of maps. -/
def projectiveLeftCohomologyIsoExt (n : ℕ) :
    projectiveLeftCohomologyFunctor R L n ≅ projectiveLeftExtFunctor R L n :=
  NatIso.ofComponents (fun M => leftCoefficientHomologyIsoExtOfProjective R L M n)
    (fun g => leftCoefficientHomologyIsoExtOfProjective_naturality R L g n)

/-- Native derived-category Ext with the same fixed first object and
coefficient lift as the projective comparison. -/
abbrev projectiveLeftDerivedExtFunctor (n : ℕ) : ModuleCat.{w} U ⥤ ModuleCat.{max u v w} R :=
  ModuleCat.uliftFunctor.{max u v, w} U ⋙
    Abelian.linearExtFunctorObj R (liftedEnvelopingTrivial.{u, v, w} R L) n

/-- The coefficient natural isomorphism to native derived-category Ext. -/
def projectiveLeftCohomologyIsoDerivedExt (n : ℕ) :
    projectiveLeftCohomologyFunctor R L n ≅ projectiveLeftDerivedExtFunctor R L n :=
  projectiveLeftCohomologyIsoExt R L n ≪≫
    isoWhiskerLeft (ModuleCat.uliftFunctor.{max u v, w} U)
      (Abelian.firstVariableLinearExtIso R (liftedEnvelopingTrivial.{u, v, w} R L) n)

/-- Its objectwise comparison is the projective derived Ext map. -/
@[simp]
theorem projectiveLeftCohomologyIsoDerivedExt_app (M : ModuleCat.{w} U) (n : ℕ) :
    (projectiveLeftCohomologyIsoDerivedExt R L n).app M =
      leftCoefficientHomologyIsoDerivedExtOfProjective R L M n := rfl

/-- Right-derived linear Hom evaluated on the independent coefficient
lift, with the trivial enveloping module fixed in the first variable. -/
abbrev projectiveLeftRightDerivedFunctor (n : ℕ) : ModuleCat.{w} U ⥤ ModuleCat.{max u v w} R :=
  ModuleCat.uliftFunctor.{max u v, w} U ⋙
    (((linearCoyoneda R (ModuleCat.{max u v w} U)).obj
      (op (liftedEnvelopingTrivial.{u, v, w} R L))).rightDerived n)

/-- The coefficient natural isomorphism to right-derived linear Hom. -/
def projectiveLeftCohomologyIsoRightDerived (n : ℕ) :
    projectiveLeftCohomologyFunctor R L n ≅ projectiveLeftRightDerivedFunctor R L n :=
  projectiveLeftCohomologyIsoExt R L n ≪≫
    (isoWhiskerLeft (ModuleCat.uliftFunctor.{max u v, w} U)
      (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt R
        (liftedEnvelopingTrivial.{u, v, w} R L) n)).symm

/-- Its components retain the projective right-derived Hom comparison. -/
@[simp]
theorem projectiveLeftCohomologyIsoRightDerived_app (M : ModuleCat.{w} U) (n : ℕ) :
    (projectiveLeftCohomologyIsoRightDerived R L n).app M =
      leftCoefficientHomologyIsoRightDerivedOfProjective R L M n := rfl

end ChevalleyEilenberg
