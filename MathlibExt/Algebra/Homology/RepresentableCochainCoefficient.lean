/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RepresentableCochainHomology

/-!
# Additive coefficient transport of represented cochains

An additive functor applies to a closed morphism `Z → K^n` and to its primitive.
The native comparison between the image of `Z[0]` and `(F Z)[0]` puts the resulting
cohomology class in the original single-source convention.

This normalized class map is natural in the target, the generator and a natural
transformation of coefficient functors. For categories sharing their morphism
universe, it is the homology map of the actual componentwise represented-cochain
map. No exactness or preservation of products is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v u' v' u'' v''

namespace CategoryTheory.DerivedCoyoneda

open CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {E : Type u''} [Category.{v''} E] [Abelian E]

/-- Coefficient transport of single-source classes uses the inverse of the
native mapped-single comparison. -/
def singleCohomologyClassCoefficient (F : C ⥤ D) [F.Additive]
    (Z : C) (K : CochainComplex C ℤ) (n : ℤ) :
    CohomologyClass ((singleFunctor C 0).obj Z) K n →+
      CohomologyClass ((singleFunctor D 0).obj (F.obj Z))
        ((F.mapHomologicalComplex (.up ℤ)).obj K) n :=
  (CohomologyClass.precomp ((F.mapCochainComplexSingleFunctor 0).inv.app Z)).comp
    (CohomologyClass.mapFunctor F)

/-- The mapped single-source cochain is the native cochain of the image
morphism, after correcting its source by the actual mapped-single comparison. -/
theorem mappedFromSingle_coefficient (F : C ⥤ D) [F.Additive]
    (Z : C) (K : CochainComplex C ℤ) (n : ℤ) (a : Z ⟶ K.X n) :
    (Cochain.ofHom ((F.mapCochainComplexSingleFunctor 0).inv.app Z)).comp
        ((Cochain.fromSingleMk a (zero_add n)).map F) (zero_add n) =
      Cochain.fromSingleMk (F.map a) (zero_add n) := by
  apply (Cochain.fromSingleEquiv (X := F.obj Z)
    (K := (F.mapHomologicalComplex (.up ℤ)).obj K) (zero_add n)).injective
  rw [Cochain.fromSingleEquiv_fromSingleMk]
  simp only [Cochain.fromSingleEquiv_apply, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.map_v, Cochain.fromSingleMk_v]
  rw [F.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self, F.map_comp]
  have hc := congrArg (fun f => F.map f)
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z).inv_hom_id
  rw [F.map_comp, F.map_id] at hc
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hc, Category.id_comp]

/-- A closed image morphism has precisely the normalized coefficient class. -/
@[simp]
theorem singleCohomologyClassCoefficient_mk (F : C ⥤ D) [F.Additive]
    (Z : C) (K : CochainComplex C ℤ) (n : ℤ)
    (a : Z ⟶ K.X n) (ha : a ≫ K.d n (n + 1) = 0) :
    singleCohomologyClassCoefficient F Z K n
        (CohomologyClass.mk (Cocycle.fromSingleMk a (zero_add n) (n + 1) rfl ha)) =
      CohomologyClass.mk (Cocycle.fromSingleMk (F.map a) (zero_add n) (n + 1) rfl
        (by change F.map a ≫ F.map (K.d n (n + 1)) = 0
            rw [← F.map_comp, ha, F.map_zero])) := by
  change CohomologyClass.mk
      (((Cocycle.fromSingleMk a (zero_add n) (n + 1) rfl ha).mapFunctor F).precomp
        ((F.mapCochainComplexSingleFunctor 0).inv.app Z)) = _
  congr 1
  apply Cocycle.ext
  exact mappedFromSingle_coefficient F Z K n a

/-- Coefficient transport commutes with the actual target chain map. -/
theorem singleCohomologyClassCoefficient_naturality (F : C ⥤ D) [F.Additive]
    (Z : C) {K L : CochainComplex C ℤ} (g : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((singleFunctor C 0).obj Z) K n) :
    singleCohomologyClassCoefficient F Z L n (CohomologyClass.postcomp g x) =
      CohomologyClass.postcomp ((F.mapHomologicalComplex (.up ℤ)).map g)
        (singleCohomologyClassCoefficient F Z K n x) := by
  change CohomologyClass.precomp _
      (CohomologyClass.mapFunctor F (CohomologyClass.postcomp g x)) = _
  rw [CohomologyClass.mapFunctor_postcomp, CohomologyClass.precomp_postcomp]

/-- Coefficient transport commutes with a morphism of generators. -/
theorem singleCohomologyClassCoefficient_generator (F : C ⥤ D) [F.Additive]
    {Z Z' : C} (f : Z' ⟶ Z) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((singleFunctor C 0).obj Z) K n) :
    singleCohomologyClassCoefficient F Z' K n
        (CohomologyClass.precomp ((singleFunctor C 0).map f) x) =
      CohomologyClass.precomp ((singleFunctor D 0).map (F.map f))
        (singleCohomologyClassCoefficient F Z K n x) := by
  change CohomologyClass.precomp _
      (CohomologyClass.mapFunctor F (CohomologyClass.precomp _ x)) = _
  rw [CohomologyClass.mapFunctor_precomp, CohomologyClass.precomp_comp,
    CohomologyClass.precomp_comp]
  rw [← (F.mapCochainComplexSingleFunctor 0).inv.naturality f]

/-- A natural transformation of additive coefficient functors gives a genuine
square, including its component at the generator. -/
theorem singleCohomologyClassCoefficient_natTrans
    (F G : C ⥤ D) [F.Additive] [G.Additive] (η : F ⟶ G)
    (Z : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((singleFunctor C 0).obj Z) K n) :
    CohomologyClass.postcomp ((η.mapHomologicalComplex (.up ℤ)).app K)
        (singleCohomologyClassCoefficient F Z K n x) =
      CohomologyClass.precomp ((singleFunctor D 0).map (η.app Z))
        (singleCohomologyClassCoefficient G Z K n x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨a, ha, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [singleCohomologyClassCoefficient_mk, singleCohomologyClassCoefficient_mk,
    CohomologyClass.postcomp_mk, CohomologyClass.precomp_mk]
  rw [← Cocycle.fromSingleMk_postcomp, ← Cocycle.fromSingleMk_precomp]
  change CohomologyClass.mk (Cocycle.fromSingleMk
      (F.map a ≫ η.app (K.X n)) (zero_add n) (n + 1) rfl _) =
    CohomologyClass.mk (Cocycle.fromSingleMk
      (η.app Z ≫ G.map a) (zero_add n) (n + 1) rfl _)
  rw [η.naturality a]

@[simp]
theorem singleCohomologyClassCoefficient_id (Z : C) (K : CochainComplex C ℤ)
    (n : ℤ) (x : CohomologyClass ((singleFunctor C 0).obj Z) K n) :
    singleCohomologyClassCoefficient (𝟭 C) Z K n x = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨a, ha, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [singleCohomologyClassCoefficient_mk]

/-- Consecutive coefficient functors have the same normalized class as their
composite. No exactness assumption occurs. -/
theorem singleCohomologyClassCoefficient_comp (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] (Z : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((singleFunctor C 0).obj Z) K n) :
    singleCohomologyClassCoefficient G (F.obj Z)
        ((F.mapHomologicalComplex (.up ℤ)).obj K) n
        (singleCohomologyClassCoefficient F Z K n x) =
      singleCohomologyClassCoefficient (F ⋙ G) Z K n x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨a, ha, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [singleCohomologyClassCoefficient_mk, singleCohomologyClassCoefficient_mk,
    singleCohomologyClassCoefficient_mk]

end CategoryTheory.DerivedCoyoneda

section CommonHomUniverse

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  {E : Type u''} [Category.{v} E] [Abelian E]

namespace CochainComplex.HomComplex

/-- The actual native Hom-complex morphism obtained by an additive functor.
Only the common universe of the abelian-group targets is needed here. -/
def mapFunctor (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ) :
    HomComplex K L ⟶
      HomComplex ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) where
  f n := AddCommGrpCat.ofHom
    { toFun z := z.map F
      map_zero' := by simp
      map_add' z w := by simp }
  comm' i j hij := by
    ext z
    exact δ_map i j z F

/-- The native class equivalence reads the actual additive-functor homology map. -/
theorem homologyAddEquiv_mapFunctor (F : C ⥤ D) [F.Additive]
    (K L : CochainComplex C ℤ) (n : ℤ) (x : (HomComplex K L).homology n) :
    homologyAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
        (HomologicalComplex.homologyMap (mapFunctor F K L) n x) =
      CohomologyClass.mapFunctor F (homologyAddEquiv K L n x) := by
  let φ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat (.up ℤ) n).map
    (mapFunctor F K L)
  let γ : ShortComplex.LeftHomologyMapData φ (leftHomologyData K L n)
      (leftHomologyData ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n) :=
    { φK := AddCommGrpCat.ofHom (Cocycle.mapFunctorAddHom F)
      φH := AddCommGrpCat.ofHom (CohomologyClass.mapFunctor F)
      commi := by ext z; rfl
      commf' := by ext b; apply Cocycle.ext; exact (δ_map _ n b F).symm
      commπ := by ext z; rfl }
  exact ConcreteCategory.congr_hom γ.homologyMap_comm x

end CochainComplex.HomComplex

namespace CategoryTheory.DerivedCoyoneda

open CochainComplex HomComplex

/-- The represented-cochain map applies the actual functor to every morphism. -/
def representedCochainCoefficient (F : C ⥤ D) [F.Additive]
    (Z : C) (K : CochainComplex C ℤ) :
    ((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).obj K ⟶
      ((preadditiveCoyoneda.obj (op (F.obj Z))).mapHomologicalComplex (.up ℤ)).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj K) where
  f n := AddCommGrpCat.ofHom (F.mapAddHom (X := Z) (Y := K.X n))
  comm' i j hij := by ext a; exact (F.map_comp a (K.d i j)).symm

/-- The actual coefficient cochain map agrees with native transport and the
original mapped-single source comparison. -/
theorem mappedComplexIsoHomSingle_coefficient (F : C ⥤ D) [F.Additive]
    (Z : C) (K : CochainComplex C ℤ) :
    representedCochainCoefficient F Z K ≫
        (mappedComplexIsoHomSingle (F.obj Z)
          ((F.mapHomologicalComplex (.up ℤ)).obj K)).hom =
      (mappedComplexIsoHomSingle Z K).hom ≫
        HomComplex.mapFunctor F ((singleFunctor C 0).obj Z) K ≫
        HomComplex.map ((F.mapCochainComplexSingleFunctor 0).inv.app Z)
          (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K)) := by
  ext n a
  change Cochain.fromSingleMk (F.map a) (zero_add n) =
    ((Cochain.ofHom ((F.mapCochainComplexSingleFunctor 0).inv.app Z)).comp
      ((Cochain.fromSingleMk a (zero_add n)).map F) (zero_add n)).comp
        (Cochain.ofHom (𝟙 _)) (add_zero n)
  rw [Cochain.comp_id]
  exact (mappedFromSingle_coefficient F Z K n a).symm

/-- The single-source class chart commutes with homology of the actual
componentwise coefficient cochain map. -/
theorem singleCohomologyIso_coefficient (F : C ⥤ D) [F.Additive]
    (Z : C) (K : CochainComplex C ℤ) (n : ℤ) :
    HomologicalComplex.homologyMap (representedCochainCoefficient F Z K) n ≫
        (singleCohomologyIso (F.obj Z) ((F.mapHomologicalComplex (.up ℤ)).obj K) n).hom =
      (singleCohomologyIso Z K n).hom ≫
        AddCommGrpCat.ofHom (singleCohomologyClassCoefficient F Z K n) := by
  ext x
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (mappedComplexIsoHomSingle_coefficient F Z K)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have hx := ConcreteCategory.congr_hom h x
  simp only [AddCommGrpCat.comp_apply] at hx
  change HomComplex.homologyAddEquiv ((singleFunctor D 0).obj (F.obj Z))
      ((F.mapHomologicalComplex (.up ℤ)).obj K) n
      (HomologicalComplex.homologyMap
        (mappedComplexIsoHomSingle (F.obj Z) ((F.mapHomologicalComplex (.up ℤ)).obj K)).hom
        n (HomologicalComplex.homologyMap (representedCochainCoefficient F Z K) n x)) =
    CohomologyClass.precomp ((F.mapCochainComplexSingleFunctor 0).inv.app Z)
      (CohomologyClass.mapFunctor F
        (HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) K n
          (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).hom n x)))
  rw [hx, HomComplex.homologyAddEquiv_map, CohomologyClass.postcomp_id,
    HomComplex.homologyAddEquiv_mapFunctor]

/-- Coefficient cochain transport is natural in the actual target chain map. -/
theorem representedCochainCoefficient_naturality (F : C ⥤ D) [F.Additive]
    (Z : C) {K L : CochainComplex C ℤ} (g : K ⟶ L) :
    (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).map g) ≫
        representedCochainCoefficient F Z L =
      representedCochainCoefficient F Z K ≫
        (((preadditiveCoyoneda.obj (op (F.obj Z))).mapHomologicalComplex (.up ℤ)).map
          ((F.mapHomologicalComplex (.up ℤ)).map g)) := by
  ext n a
  exact F.map_comp a (g.f n)

/-- Generator naturality of the actual coefficient cochain map. -/
theorem representedCochainCoefficient_generator (F : C ⥤ D) [F.Additive]
    {Z Z' : C} (f : Z' ⟶ Z) (K : CochainComplex C ℤ) :
    ((preadditiveCoyoneda.map f.op).mapHomologicalComplex (.up ℤ)).app K ≫
        representedCochainCoefficient F Z' K =
      representedCochainCoefficient F Z K ≫
        ((preadditiveCoyoneda.map (F.map f).op).mapHomologicalComplex (.up ℤ)).app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  ext n a
  exact F.map_comp f a

/-- Consecutive additive coefficient cochain maps apply the composite functor. -/
theorem representedCochainCoefficient_comp (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] (Z : C) (K : CochainComplex C ℤ) :
    representedCochainCoefficient F Z K ≫
        representedCochainCoefficient G (F.obj Z)
          ((F.mapHomologicalComplex (.up ℤ)).obj K) =
      representedCochainCoefficient (F ⋙ G) Z K := by
  ext n a
  rfl

end CategoryTheory.DerivedCoyoneda
end CommonHomUniverse
