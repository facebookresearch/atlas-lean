/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageExact
public import MathlibExt.CategoryTheory.Adjunction.SectionsComparisonHomEquiv
public import MathlibExt.CategoryTheory.Abelian.Ext.RightDerivedExtZero
public import MathlibExt.CategoryTheory.Abelian.Ext.RightDerivedRepresented
public import MathlibExt.CategoryTheory.Abelian.Ext.MapInjectiveModel
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Pullback in ordinary small étale cohomology

The exact inverse-image functor maps the native Ext groups defining sheaf
cohomology. Its canonical constant-sheaf comparison supplies the first
variable of Ext. In degree zero this map is the raw pullback on global
sections obtained from the same constant-sheaf comparison and adjunctions.
All sheaves and cohomology groups retain the common coefficient universe.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex

universe u w

namespace AlgebraicGeometry.Scheme.DerivedSections

/-- Native degree-zero Ext represents actual global sections at the
unchanged common coefficient universe. -/
def smallEtaleExtZeroSectionsIso (X : Scheme.{u}) :
    Abelian.extFunctorObj.{max u w} (integralSheaf.{u, w} X) 0 ≅
      Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  NatIso.ofComponents
    (fun F ↦ (Ext.addEquiv₀.trans (integralHomSections.{u, w} X F)).toAddCommGrpIso)
    (fun {F F'} g ↦ by
      ext x
      change integralHomSections.{u, w} X F'
          (Ext.addEquiv₀ (x.comp (Ext.mk₀ g) (add_zero 0))) =
        (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map g
          (integralHomSections.{u, w} X F (Ext.addEquiv₀ x))
      rw [Abelian.ExtZeroResolution.addEquiv₀_postcomp]
      exact integralHomSections_naturality.{u, w} X (Ext.addEquiv₀ x) g)

/-- The actual ordinary right-derived sections are native sheaf cohomology;
the Ext universe stays `max u w` even when the Hom universe is larger. -/
def smallEtaleOrdinaryDerivedSectionsExtIso (X : Scheme.{u}) (n : ℕ) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).rightDerived n ≅
      Sheaf.functorH.{max u w} X.smallEtaleTopology n := by
  exact Abelian.rightDerivedRepresentedIso.{max u w} (integralSheaf.{u, w} X)
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w})
    (smallEtaleExtZeroSectionsIso.{u, w} X) n

/-- A literal cocycle in the canonical injective resolution defines an
ordinary derived-sections class through native kernel and homology maps
at the same coefficient universe. -/
def smallEtaleOrdinaryDerivedResolutionClass (X : Scheme.{u})
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}} (n : ℕ)
    (a : integralSheaf.{u, w} X ⟶ (injectiveResolution F).cocomplex.X n)
    (ha : a ≫ (injectiveResolution F).cocomplex.d n (n + 1) = 0) :
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).rightDerived n).obj F :=
  Abelian.representedResolutionClass.{max u w} (integralSheaf.{u, w} X)
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w})
    (smallEtaleExtZeroSectionsIso.{u, w} X) n a ha

/-- The ordinary comparison retains the native Ext class of the actual
resolution cocycle. -/
theorem smallEtaleOrdinaryDerivedSectionsExtIso_inv_extMk (X : Scheme.{u})
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}} (n : ℕ)
    (a : integralSheaf.{u, w} X ⟶ (injectiveResolution F).cocomplex.X n)
    (ha : a ≫ (injectiveResolution F).cocomplex.d n (n + 1) = 0) :
    (smallEtaleOrdinaryDerivedSectionsExtIso.{u, w} X n).inv.app F
        ((injectiveResolution F).extMk a (n + 1) rfl ha) =
      smallEtaleOrdinaryDerivedResolutionClass.{u, w} X n a ha :=
  Abelian.rightDerivedRepresentedIso_inv_extMk.{max u w} (integralSheaf.{u, w} X)
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w})
    (smallEtaleExtZeroSectionsIso.{u, w} X) n a ha

/-- The actual inverse-image comparison on the constant integral sheaf. -/
def smallEtaleIntegralPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleInverseImageAbelian.{u, w} f).obj (integralSheaf.{u, w} Y) ≅
      integralSheaf.{u, w} X :=
  (smallEtaleInverseImageConstantIso.{u, w} f).app
    (AddCommGrpCat.of (ULift.{max u w} ℤ))

/-- Ordinary cohomology pulls back by applying the actual exact inverse
image to Ext and precomposing with the inverse integral-sheaf comparison. -/
def smallEtaleCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (n : ℕ) :
    Sheaf.H.{max u w} F n →+
      Sheaf.H.{max u w} ((smallEtaleInverseImageAbelian.{u, w} f).obj F) n :=
  ((Ext.mk₀ (smallEtaleIntegralPullbackIso.{u, w} f).inv).precomp
      ((smallEtaleInverseImageAbelian.{u, w} f).obj F) (zero_add n)).comp
    ((smallEtaleInverseImageAbelian.{u, w} f).mapExtAddHom (integralSheaf.{u, w} Y) F n)

/-- The map on an actual cohomology class is the native exact-functor map
followed by the actual integral-sheaf comparison. -/
theorem smallEtaleCohomologyPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (n : ℕ)
    (x : Sheaf.H.{max u w} F n) :
    smallEtaleCohomologyPullback.{u, w} f F n x =
      (Ext.mk₀ (smallEtaleIntegralPullbackIso.{u, w} f).inv).comp
        (x.mapExactFunctor (smallEtaleInverseImageAbelian.{u, w} f)) (zero_add n) := rfl

/-- The literal pullback cocycle maps the actual source components,
uses the earned image-resolution map, and precomposes by the actual
integral-sheaf comparison. -/
def smallEtaleCohomologyPullbackResolutionCocycle {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (n : ℕ)
    (z : Cocycle
      ((CochainComplex.singleFunctor
        (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
        (integralSheaf.{u, w} Y)) (injectiveResolution F).cochainComplex (n : ℤ)) :
    Cocycle
      ((CochainComplex.singleFunctor
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
        (integralSheaf.{u, w} X))
      (injectiveResolution ((smallEtaleInverseImageAbelian.{u, w} f).obj F)).cochainComplex
      (n : ℤ) :=
  let G := smallEtaleInverseImageAbelian.{u, w} f
  let I := injectiveResolution F
  let J := injectiveResolution (G.obj F)
  (((z.map G).precomp ((G.mapCochainComplexSingleFunctor 0).inv.app
      (integralSheaf.{u, w} Y))).postcomp (G.mapInjectiveResolutionTo I J)).precomp
    ((CochainComplex.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) 0).map
      (smallEtaleIntegralPullbackIso.{u, w} f).inv)

/-- Ordinary restriction carries the native class of an actual source
resolution cocycle to the native class of its literal pullback cocycle.
The target-model map and augmentation homotopy are constructed from
the two actual injective resolutions. -/
theorem smallEtaleCohomologyPullback_extEquivCohomologyClass_symm_mk
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (n : ℕ)
    (z : Cocycle
      ((CochainComplex.singleFunctor
        (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
        (integralSheaf.{u, w} Y)) (injectiveResolution F).cochainComplex (n : ℤ)) :
    smallEtaleCohomologyPullback.{u, w} f F n
        ((injectiveResolution F).extEquivCohomologyClass.symm (CohomologyClass.mk z)) =
      (injectiveResolution ((smallEtaleInverseImageAbelian.{u, w} f).obj F)).
        extEquivCohomologyClass.symm (CohomologyClass.mk
          (smallEtaleCohomologyPullbackResolutionCocycle.{u, w} f F n z)) := by
  let G := smallEtaleInverseImageAbelian.{u, w} f
  let I := injectiveResolution F
  let J := injectiveResolution (G.obj F)
  rw [smallEtaleCohomologyPullback_apply,
    I.mapExactFunctor_extEquivCohomologyClass_symm_mk G J
      (G.mapInjectiveResolutionTo I J) (G.mapInjectiveResolutionHomotopy I J),
    J.mk₀_comp_extEquivCohomologyClass_symm_mk]

/-- Ordinary cohomology pullback is natural in the original coefficient sheaf. -/
theorem smallEtaleCohomologyPullback_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}} (g : F ⟶ G)
    (n : ℕ) (x : Sheaf.H.{max u w} F n) :
    smallEtaleCohomologyPullback.{u, w} f G n (Sheaf.H.map g n x) =
      Sheaf.H.map ((smallEtaleInverseImageAbelian.{u, w} f).map g) n
        (smallEtaleCohomologyPullback.{u, w} f F n x) := by
  rw [smallEtaleCohomologyPullback_apply, smallEtaleCohomologyPullback_apply,
    Sheaf.H.map_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Sheaf.H.map_apply]
  exact (Ext.comp_assoc_of_third_deg_zero
    (Ext.mk₀ (smallEtaleIntegralPullbackIso.{u, w} f).inv)
    (x.mapExactFunctor (smallEtaleInverseImageAbelian.{u, w} f))
    (Ext.mk₀ ((smallEtaleInverseImageAbelian.{u, w} f).map g)) (zero_add n)).symm

/-- The natural transformation between the two native ordinary cohomology functors. -/
def smallEtaleCohomologyPullbackNatTrans {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    Sheaf.functorH Y.smallEtaleTopology n ⟶
      smallEtaleInverseImageAbelian.{u, w} f ⋙ Sheaf.functorH X.smallEtaleTopology n where
  app F := AddCommGrpCat.ofHom (smallEtaleCohomologyPullback.{u, w} f F n)
  naturality F G g := by
    ext x
    exact smallEtaleCohomologyPullback_naturality.{u, w} f g n x

/-- In degree zero the Ext map is the literal inverse-image map on
morphisms from the constant integral sheaf. -/
theorem smallEtaleCohomologyPullback_addEquiv₀ {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w})
    (x : Sheaf.H.{max u w} F 0) :
    Ext.addEquiv₀ (smallEtaleCohomologyPullback.{u, w} f F 0 x) =
      (smallEtaleIntegralPullbackIso.{u, w} f).inv ≫
        (smallEtaleInverseImageAbelian.{u, w} f).map (Ext.addEquiv₀ x) := by
  have hm : x.mapExactFunctor (smallEtaleInverseImageAbelian.{u, w} f) =
      Ext.mk₀ ((smallEtaleInverseImageAbelian.{u, w} f).map (Ext.addEquiv₀ x)) := by
    calc
      _ = (Ext.mk₀ (Ext.addEquiv₀ x)).mapExactFunctor
          (smallEtaleInverseImageAbelian.{u, w} f) :=
        congrArg (fun a ↦ a.mapExactFunctor (smallEtaleInverseImageAbelian.{u, w} f))
          (Ext.mk₀_addEquiv₀_apply x).symm
      _ = _ := Ext.mapExactFunctor_mk₀ (smallEtaleInverseImageAbelian.{u, w} f)
        (Ext.addEquiv₀ x)
  apply (Ext.mk₀_bijective (integralSheaf.{u, w} X)
    ((smallEtaleInverseImageAbelian.{u, w} f).obj F)).injective
  rw [Ext.mk₀_addEquiv₀_apply, smallEtaleCohomologyPullback_apply, hm,
    Ext.mk₀_comp_mk₀]

private theorem integralHomSections_viaΓAdj (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})
    (f : integralSheaf.{u, w} X ⟶ F) :
    integralHomSections.{u, w} X F f =
      AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{max u w}).homEquiv
          (AddCommGrpCat.of (ULift.{max u w} ℤ)) F f) := by
  let Z := AddCommGrpCat.of (ULift.{max u w} ℤ)
  let a := constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{max u w}
  let b := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{max u w}
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) X)
  let e := Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{max u w}
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) X)
  have he : (b.homEquiv ((Sheaf.Γ X.smallEtaleTopology
      AddCommGrpCat.{max u w}).obj F) F).symm (e.hom.app F) = a.counit.app F :=
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a b F
  have hh : a.homEquiv Z F f ≫ e.hom.app F = b.homEquiv Z F f := by
    apply (b.homEquiv Z F).symm.injective
    rw [b.homEquiv_naturality_left_symm, he]
    change (a.homEquiv Z F).symm (a.homEquiv Z F f) = f
    exact (a.homEquiv Z F).symm_apply_apply f
  have ht : e.hom.app F
      (AddCommGrpCat.uliftZMultiplesAddEquiv _ (a.homEquiv Z F f)) =
        AddCommGrpCat.uliftZMultiplesAddEquiv _ (b.homEquiv Z F f) := by
    exact ConcreteCategory.congr_hom hh (ULift.up (1 : ℤ))
  change e.inv.app F (AddCommGrpCat.uliftZMultiplesAddEquiv _ (b.homEquiv Z F f)) =
    AddCommGrpCat.uliftZMultiplesAddEquiv _ (a.homEquiv Z F f)
  rw [← ht, ← ConcreteCategory.comp_apply, e.hom_inv_id_app, ConcreteCategory.id_apply]

/-- The native degree-zero Ext/sections equivalence identifies ordinary
cohomology pullback with the raw global-sections pullback of the same adjunction. -/
theorem smallEtaleCohomologyPullback_sections₀ {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w})
    (x : Sheaf.H.{max u w} F 0) :
    integralHomSections.{u, w} X ((smallEtaleInverseImageAbelian.{u, w} f).obj F)
        (Ext.addEquiv₀ (smallEtaleCohomologyPullback.{u, w} f F 0 x)) =
      (smallEtaleGlobalSectionsPullback.{u, w} f).app F
        (integralHomSections.{u, w} Y F (Ext.addEquiv₀ x)) := by
  rw [smallEtaleCohomologyPullback_addEquiv₀,
    integralHomSections_viaΓAdj, integralHomSections_viaΓAdj]
  have h := (constantSheafΓAdj Y.smallEtaleTopology AddCommGrpCat.{max u w}).
    sectionsComparison_homEquiv
      (constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{max u w})
      (smallEtaleInverseImageAbelian.{u, w} f) (smallEtaleInverseImageConstantIso.{u, w} f).inv
      (Ext.addEquiv₀ x)
  exact ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))

/-- The raw integral-sheaf morphism and an actual inverse-image model
map represent the same literal global section as the raw sections
pullback followed by that model map. -/
theorem smallEtaleGlobalSectionsPullback_integralHomSections_comp
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w})
    {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}}
    (a : integralSheaf.{u, w} Y ⟶ F)
    (q : (smallEtaleInverseImageAbelian.{u, w} f).obj F ⟶ G) :
    integralHomSections.{u, w} X G
        ((smallEtaleIntegralPullbackIso.{u, w} f).inv ≫
          (smallEtaleInverseImageAbelian.{u, w} f).map a ≫ q) =
      (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map q
        ((smallEtaleGlobalSectionsPullback.{u, w} f).app F
          (integralHomSections.{u, w} Y F a)) := by
  have h := smallEtaleCohomologyPullback_sections₀.{u, w} f F (Ext.mk₀ a)
  rw [smallEtaleCohomologyPullback_addEquiv₀] at h
  have ha : Ext.addEquiv₀ (Ext.mk₀ a) = a := Ext.addEquiv₀.apply_symm_apply a
  rw [ha] at h
  simpa only [Category.assoc] using
    (integralHomSections_naturality.{u, w} X
      ((smallEtaleIntegralPullbackIso.{u, w} f).inv ≫
        (smallEtaleInverseImageAbelian.{u, w} f).map a) q).trans
      (congrArg (fun b ↦
        (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map q b) h)

/-- The literal pullback cocycle on supplied injective resolutions uses
the same inverse-image map and the earned image-resolution comparison. -/
def smallEtaleCohomologyPullbackResolutionCocycleOfResolution
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}}
    (I : InjectiveResolution F)
    (J : InjectiveResolution ((smallEtaleInverseImageAbelian.{u, w} f).obj F))
    (n : ℕ)
    (z : Cocycle
      ((CochainComplex.singleFunctor
        (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
        (integralSheaf.{u, w} Y)) I.cochainComplex (n : ℤ)) :
    Cocycle
      ((CochainComplex.singleFunctor
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
        (integralSheaf.{u, w} X)) J.cochainComplex (n : ℤ) :=
  let G := smallEtaleInverseImageAbelian.{u, w} f
  (((z.map G).precomp ((G.mapCochainComplexSingleFunctor 0).inv.app
      (integralSheaf.{u, w} Y))).postcomp (G.mapInjectiveResolutionTo I J)).precomp
    ((CochainComplex.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) 0).map
      (smallEtaleIntegralPullbackIso.{u, w} f).inv)

/-- Ordinary restriction is computed on the supplied resolution pair
by its actual mapped cocycle and augmentation-preserving model map. -/
theorem smallEtaleCohomologyPullback_extEquivCohomologyClass_symm_mk_ofResolution
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}}
    (I : InjectiveResolution F)
    (J : InjectiveResolution ((smallEtaleInverseImageAbelian.{u, w} f).obj F))
    (n : ℕ)
    (z : Cocycle
      ((CochainComplex.singleFunctor
        (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
        (integralSheaf.{u, w} Y)) I.cochainComplex (n : ℤ)) :
    smallEtaleCohomologyPullback.{u, w} f F n
        (I.extEquivCohomologyClass.symm (CohomologyClass.mk z)) =
      J.extEquivCohomologyClass.symm (CohomologyClass.mk
        (smallEtaleCohomologyPullbackResolutionCocycleOfResolution.{u, w} f I J n z)) := by
  let G := smallEtaleInverseImageAbelian.{u, w} f
  dsimp only [smallEtaleCohomologyPullbackResolutionCocycleOfResolution]
  rw [smallEtaleCohomologyPullback_apply,
    I.mapExactFunctor_extEquivCohomologyClass_symm_mk G J
      (G.mapInjectiveResolutionTo I J) (G.mapInjectiveResolutionHomotopy I J),
    J.mk₀_comp_extEquivCohomologyClass_symm_mk]

/-- The literal mapped cocycle and the actual sections map on the supplied
resolution pair have the same component in every cohomological degree. -/
theorem smallEtaleCohomologyPullbackResolutionCocycleOfResolution_sections_component
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}}
    (I : InjectiveResolution F)
    (J : InjectiveResolution ((smallEtaleInverseImageAbelian.{u, w} f).obj F))
    (n : ℕ) (a : integralSheaf.{u, w} Y ⟶ I.cochainComplex.X (n : ℤ))
    (ha : a ≫ I.cochainComplex.d (n : ℤ) ((n : ℤ) + 1) = 0) :
    let G := smallEtaleInverseImageAbelian.{u, w} f
    let q := G.mapInjectiveResolutionTo I J
    let r := ((smallEtaleGlobalSectionsPullback.{u, w} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).app I.cochainComplex ≫
      ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map q
    integralHomSections.{u, w} X (J.cochainComplex.X (n : ℤ))
        (Cochain.fromSingleEquiv (zero_add (n : ℤ))
          (smallEtaleCohomologyPullbackResolutionCocycleOfResolution.{u, w} f I J n
            (Cocycle.fromSingleMk a (zero_add (n : ℤ)) ((n : ℤ) + 1) rfl ha) :
            Cochain ((CochainComplex.singleFunctor
              (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
                (integralSheaf.{u, w} X)) J.cochainComplex (n : ℤ))) =
      r.f (n : ℤ) (integralHomSections.{u, w} Y (I.cochainComplex.X (n : ℤ)) a) := by
  let G := smallEtaleInverseImageAbelian.{u, w} f
  let q := G.mapInjectiveResolutionTo I J
  let z := smallEtaleCohomologyPullbackResolutionCocycleOfResolution.{u, w} f I J n
    (Cocycle.fromSingleMk a (zero_add (n : ℤ)) ((n : ℤ) + 1) rfl ha)
  have hz : Cochain.fromSingleEquiv (zero_add (n : ℤ)) (z : Cochain _ _ (n : ℤ)) =
      (smallEtaleIntegralPullbackIso.{u, w} f).inv ≫ G.map a ≫ q.f (n : ℤ) := by
    dsimp only [z, smallEtaleCohomologyPullbackResolutionCocycleOfResolution]
    rw [Cocycle.fromSingleMk_map G, ← Cocycle.fromSingleMk_postcomp,
      ← Cocycle.fromSingleMk_precomp]
    simp only [Cocycle.fromSingleMk_coe, Cochain.fromSingleEquiv_fromSingleMk,
      Category.assoc]
  dsimp only
  rw [hz]
  change integralHomSections.{u, w} X (J.cochainComplex.X (n : ℤ))
      ((smallEtaleIntegralPullbackIso.{u, w} f).inv ≫ G.map a ≫ q.f (n : ℤ)) =
    ((smallEtaleGlobalSectionsPullback.{u, w} f).app (I.cochainComplex.X (n : ℤ)) ≫
      (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map (q.f (n : ℤ)))
        (integralHomSections.{u, w} Y (I.cochainComplex.X (n : ℤ)) a)
  rw [ConcreteCategory.comp_apply]
  exact smallEtaleGlobalSectionsPullback_integralHomSections_comp.{u, w} f
    (I.cochainComplex.X (n : ℤ)) a (q.f (n : ℤ))

/-- The supplied-resolution cocycle specializes to the existing literal
canonical-resolution pullback without changing its raw components. -/
theorem smallEtaleCohomologyPullbackResolutionCocycleOfResolution_injectiveResolution
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (n : ℕ)
    (z : Cocycle
      ((CochainComplex.singleFunctor
        (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj
        (integralSheaf.{u, w} Y)) (injectiveResolution F).cochainComplex (n : ℤ)) :
    smallEtaleCohomologyPullbackResolutionCocycleOfResolution.{u, w} f
        (injectiveResolution F)
        (injectiveResolution ((smallEtaleInverseImageAbelian.{u, w} f).obj F)) n z =
      smallEtaleCohomologyPullbackResolutionCocycle.{u, w} f F n z := rfl

end AlgebraicGeometry.Scheme.DerivedSections
