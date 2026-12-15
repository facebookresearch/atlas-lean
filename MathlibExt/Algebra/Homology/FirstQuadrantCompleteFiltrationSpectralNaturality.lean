/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationFunctor

/-!
# Naturality of complete-filtration interval cones and connecting maps

Let C be a preadditive category with a zero object and finite coproducts,
and let K,L be bicomplexes with both differentials lowering nonnegative
degrees. Their complete horizontal filtrations F_a are indexed by
EInt = ℤ ∪ {−∞,+∞}. A bicomplex map f : K → L gives a natural
map of the filtration diagrams.

After reindexing chain degree n to cochain degree −n, this map induces
Cone(F_a(K) → F_b(K)) → Cone(F_a(L) → F_b(L))
for every a ≤ b. The interval maps commute with the connecting maps
of composable filtration inclusions, so they define a morphism of
triangulated spectral objects in the cochain homotopy category.
For abelian C, applying the homological functor gives the induced
abelian spectral-object morphism. The category object and morphism
universes remain independent.

The original bounded-coproduct filtration is retained separately in
`HomologicalComplex₂.LegacyCoproduct`, with its original stage objects, maps
and endpoints. No equality between the distinct chosen stage presentations
is postulated; canonical Main definitions remain the primary model.
-/

@[expose] public section

open CategoryTheory Limits ComposableArrows Pretriangulated

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

noncomputable section


universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)}


/-- For a preadditive category C with a zero object and finite
coproducts, a map f : K → L of nonnegative homological bicomplexes
gives a natural transformation of their complete EInt-indexed
filtration diagrams after chain degree n is placed in cochain
degree −n. At stage a it is the extended filtered total map F_a(f). -/
noncomputable def horizontalCompleteFiltrationCochainDiagramNatTrans
    (f : K ⟶ L) :
    horizontalCompleteFiltrationCochainDiagram K ⟶
      horizontalCompleteFiltrationCochainDiagram L :=
  Functor.whiskerRight
    (horizontalCompleteTotalFilteredObjectMap f).natTrans
    (ComplexShape.embeddingDownNat.extendFunctor C)

@[simp]
theorem horizontalCompleteFiltrationCochainDiagramNatTrans_app
    (f : K ⟶ L) (i : EInt) :
    (horizontalCompleteFiltrationCochainDiagramNatTrans f).app i =
      HomologicalComplex.extendMap
        (horizontalCompleteFilteredTotalComplexMapOfBicomplex f i)
        ComplexShape.embeddingDownNat :=
  rfl

/-- For nonnegative homological bicomplexes K,L in a preadditive
category with a zero object and finite coproducts, a map f : K → L
gives the natural cone map for every a ≤ b in EInt:
Cone(F_a(K) → F_b(K)) → Cone(F_a(L) → F_b(L)).
Its endpoint maps are F_a(f) and F_b(f), and their commuting square
is the naturality of the filtration diagram. -/
noncomputable def horizontalCompleteFiltrationMappingConeNatTrans
    (f : K ⟶ L) :
    ((horizontalCompleteFiltrationCochainDiagram K).mapComposableArrows 1 ⋙
        HomotopyCategory.composableArrowsFunctor C) ⟶
      ((horizontalCompleteFiltrationCochainDiagram L).mapComposableArrows 1 ⋙
        HomotopyCategory.composableArrowsFunctor C) where
  app D :=
    let η := horizontalCompleteFiltrationCochainDiagramNatTrans f
    CochainComplex.mappingCone.map
      ((horizontalCompleteFiltrationCochainDiagram K).map (D.map' 0 1))
      ((horizontalCompleteFiltrationCochainDiagram L).map (D.map' 0 1))
      (η.app (D.obj 0)) (η.app (D.obj 1))
      (η.naturality (D.map' 0 1))
  naturality X Y φ := by
    let η := horizontalCompleteFiltrationCochainDiagramNatTrans f
    dsimp [HomotopyCategory.composableArrowsFunctor]
    erw [← CochainComplex.mappingCone.map_comp,
      ← CochainComplex.mappingCone.map_comp]
    congr 1
    · exact η.naturality (φ.app 0)
    · exact η.naturality (φ.app 1)

@[simp]
theorem horizontalCompleteFiltrationMappingConeNatTrans_app
    (f : K ⟶ L) (D : ComposableArrows EInt 1) :
    (horizontalCompleteFiltrationMappingConeNatTrans f).app D =
      CochainComplex.mappingCone.map
        ((horizontalCompleteFiltrationCochainDiagram K).map (D.map' 0 1))
        ((horizontalCompleteFiltrationCochainDiagram L).map (D.map' 0 1))
        ((horizontalCompleteFiltrationCochainDiagramNatTrans f).app (D.obj 0))
        ((horizontalCompleteFiltrationCochainDiagramNatTrans f).app (D.obj 1))
        ((horizontalCompleteFiltrationCochainDiagramNatTrans f).naturality
          (D.map' 0 1)) :=
  rfl


/-- For a bicomplex map f : K → L in a preadditive category
with a zero object and finite coproducts, the complete filtration
cone maps define a morphism of triangulated spectral objects in
HomotopyCategory(C,up ℤ), indexed by EInt.
They commute with the connecting map for every composable pair
of filtration inclusions. -/
noncomputable def horizontalCompleteFiltrationTriangulatedSpectralObjectMap
    (f : K ⟶ L) :
    horizontalCompleteFiltrationTriangulatedSpectralObject K ⟶
      horizontalCompleteFiltrationTriangulatedSpectralObject L where
  hom := Functor.whiskerRight
    (horizontalCompleteFiltrationMappingConeNatTrans f)
    (HomotopyCategory.quotient C (ComplexShape.up ℤ))
  comm {i j k} a b := by
    let F := horizontalCompleteFiltrationCochainDiagram K
    let G := horizontalCompleteFiltrationCochainDiagram L
    let η := horizontalCompleteFiltrationCochainDiagramNatTrans f
    let τ : CochainComplex.mappingConeCompTriangle (F.map a) (F.map b) ⟶
        CochainComplex.mappingConeCompTriangle (G.map a) (G.map b) := by
      have hm : (F.map a ≫ F.map b) ≫ η.app k =
          η.app i ≫ (G.map a ≫ G.map b) := by
        rw [Category.assoc, η.naturality b, ← Category.assoc, η.naturality a, Category.assoc]
      refine Triangle.homMk _ _
        (CochainComplex.mappingCone.map (F.map a) (G.map a)
          (η.app i) (η.app j) (η.naturality a))
        (CochainComplex.mappingCone.map (F.map a ≫ F.map b) (G.map a ≫ G.map b)
          (η.app i) (η.app k) hm)
        (CochainComplex.mappingCone.map (F.map b) (G.map b)
          (η.app j) (η.app k) (η.naturality b)) ?_ ?_ ?_
      · dsimp [CochainComplex.mappingConeCompTriangle]
        rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
        congr 1
        · simp only [Category.id_comp, Category.comp_id]
        · exact η.naturality b
      · dsimp [CochainComplex.mappingConeCompTriangle]
        rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
        congr 1
        · exact η.naturality a
        · simp only [Category.id_comp, Category.comp_id]
      · have h := CochainComplex.mappingConeCompTriangle_mor₃_naturality
          (F.map a) (F.map b) (G.map a) (G.map b)
            (homMk₂ (η.app i) (η.app j) (η.app k) (η.naturality a) (η.naturality b))
        exact h.symm
    have h := ((HomotopyCategory.quotient C
      (ComplexShape.up ℤ)).mapTriangle.map τ).comm₃
    let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
    have hIdKa : Q.map (𝟙 (CochainComplex.mappingCone (F.map a))) =
        𝟙 (Q.obj (CochainComplex.mappingCone (F.map a))) := Q.map_id _
    have hIdKb : Q.map (𝟙 (CochainComplex.mappingCone (F.map b))) =
        𝟙 (Q.obj (CochainComplex.mappingCone (F.map b))) := Q.map_id _
    have hIdLa : Q.map (𝟙 (CochainComplex.mappingCone (G.map a))) =
        𝟙 (Q.obj (CochainComplex.mappingCone (G.map a))) := Q.map_id _
    have hIdLb : Q.map (𝟙 (CochainComplex.mappingCone (G.map b))) =
        𝟙 (Q.obj (CochainComplex.mappingCone (G.map b))) := Q.map_id _
    have hShiftKa : (𝟙 (Q.obj (CochainComplex.mappingCone (F.map a))))⟦(1 : ℤ)⟧' =
        𝟙 ((Q.obj (CochainComplex.mappingCone (F.map a)))⟦(1 : ℤ)⟧) :=
      (shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)).map_id _
    have hShiftLa : (𝟙 (Q.obj (CochainComplex.mappingCone (G.map a))))⟦(1 : ℤ)⟧' =
        𝟙 ((Q.obj (CochainComplex.mappingCone (G.map a)))⟦(1 : ℤ)⟧) :=
      (shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)).map_id _
    change
      (Q.map (CochainComplex.mappingCone.map (F.map b) (F.map b) (𝟙 _) (𝟙 _)
          (by simp only [Category.id_comp, Category.comp_id])) ≫
        (Q.mapTriangle.obj (CochainComplex.mappingConeCompTriangle (F.map a) (F.map b))).mor₃ ≫
          (Q.map (CochainComplex.mappingCone.map (F.map a) (F.map a) (𝟙 _) (𝟙 _)
            (by simp only [Category.id_comp, Category.comp_id])))⟦(1 : ℤ)⟧') ≫
        (Q.map ((horizontalCompleteFiltrationMappingConeNatTrans f).app (mk₁ a)))⟦(1 : ℤ)⟧' =
      Q.map ((horizontalCompleteFiltrationMappingConeNatTrans f).app (mk₁ b)) ≫
        (Q.map (CochainComplex.mappingCone.map (G.map b) (G.map b) (𝟙 _) (𝟙 _)
            (by simp only [Category.id_comp, Category.comp_id])) ≫
          (Q.mapTriangle.obj
            (CochainComplex.mappingConeCompTriangle (G.map a) (G.map b))).mor₃ ≫
            (Q.map (CochainComplex.mappingCone.map (G.map a) (G.map a) (𝟙 _) (𝟙 _)
              (by simp only [Category.id_comp, Category.comp_id])))⟦(1 : ℤ)⟧')
    rw [CochainComplex.mappingCone.map_id, CochainComplex.mappingCone.map_id,
      CochainComplex.mappingCone.map_id, CochainComplex.mappingCone.map_id]
    erw [hIdKb, hIdKa, hIdLb, hIdLa, hShiftKa, hShiftLa,
      Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    simpa only [F, G, η, τ, Q, Triangle.homMk, CategoryTheory.Pretriangulated.Triangle.mk,
      CategoryTheory.Functor.mapTriangle, CategoryTheory.Functor.mapComposableArrows,
      CategoryTheory.Functor.whiskeringRight, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.comp_map, HomotopyCategory.composableArrowsFunctor,
      CochainComplex.mappingConeCompTriangle, ComposableArrows.mk₁, ComposableArrows.map',
      ComposableArrows.Mk₁.obj, ComposableArrows.Mk₁.map,
      horizontalCompleteFiltrationMappingConeNatTrans, Category.assoc] using h

@[simp]
theorem horizontalCompleteFiltrationTriangulatedSpectralObjectMap_hom_app
    (f : K ⟶ L) (D : ComposableArrows EInt 1) :
    (horizontalCompleteFiltrationTriangulatedSpectralObjectMap f).hom.app D =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((horizontalCompleteFiltrationMappingConeNatTrans f).app D) :=
  rfl

end HomologicalComplex₂

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)}

/-- For a map f : K → L of nonnegative homological bicomplexes
in an abelian category C, taking homology of the complete
triangulated interval-cone morphism gives the map between their
abelian spectral objects. Its interval groups and connecting
morphisms are those of the complete horizontal filtration. -/
noncomputable def horizontalCompleteFiltrationSpectralObjectMap (f : K ⟶ L) :
    K.partialTotalSpectralObject ⟶
      L.partialTotalSpectralObject :=
  (CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0) EInt).map
      (horizontalCompleteFiltrationTriangulatedSpectralObjectMap f)

end HomologicalComplex₂

end

@[expose] public section

open CategoryTheory Limits ComposableArrows Pretriangulated

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace HomologicalComplex₂.LegacyCoproduct

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)}

/-- A bicomplex map induces a natural transformation between the complete
filtration diagrams reindexed as integer cochain complexes. -/
noncomputable def horizontalCompleteFiltrationCochainDiagramNatTrans
    (f : K ⟶ L) :
    horizontalCompleteFiltrationCochainDiagram K ⟶
      horizontalCompleteFiltrationCochainDiagram L :=
  Functor.whiskerRight
    (horizontalCompleteTotalFilteredObjectMap f).natTrans
    (ComplexShape.embeddingDownNat.extendFunctor C)

@[simp]
theorem horizontalCompleteFiltrationCochainDiagramNatTrans_app
    (f : K ⟶ L) (i : EInt) :
    (horizontalCompleteFiltrationCochainDiagramNatTrans f).app i =
      HomologicalComplex.extendMap
        (horizontalCompleteFilteredTotalComplexMapOfBicomplex f i)
        ComplexShape.embeddingDownNat :=
  rfl

/-- A bicomplex map induces a natural transformation between the mapping-cone
functors of the two complete filtrations. -/
noncomputable def horizontalCompleteFiltrationMappingConeNatTrans
    (f : K ⟶ L) :
    horizontalCompleteFiltrationMappingConeFunctor K ⟶
      horizontalCompleteFiltrationMappingConeFunctor L where
  app D :=
    let η := horizontalCompleteFiltrationCochainDiagramNatTrans f
    CochainComplex.mappingCone.map
      ((horizontalCompleteFiltrationCochainDiagram K).map (D.map' 0 1))
      ((horizontalCompleteFiltrationCochainDiagram L).map (D.map' 0 1))
      (η.app (D.obj 0)) (η.app (D.obj 1))
      (η.naturality (D.map' 0 1))
  naturality X Y φ := by
    let η := horizontalCompleteFiltrationCochainDiagramNatTrans f
    dsimp [horizontalCompleteFiltrationMappingConeFunctor]
    rw [← CochainComplex.mappingCone.map_comp,
      ← CochainComplex.mappingCone.map_comp]
    congr 1
    · exact η.naturality (φ.app 0)
    · exact η.naturality (φ.app 1)

@[simp]
theorem horizontalCompleteFiltrationMappingConeNatTrans_app
    (f : K ⟶ L) (D : ComposableArrows EInt 1) :
    (horizontalCompleteFiltrationMappingConeNatTrans f).app D =
      CochainComplex.mappingCone.map
        ((horizontalCompleteFiltrationCochainDiagram K).map (D.map' 0 1))
        ((horizontalCompleteFiltrationCochainDiagram L).map (D.map' 0 1))
        ((horizontalCompleteFiltrationCochainDiagramNatTrans f).app (D.obj 0))
        ((horizontalCompleteFiltrationCochainDiagramNatTrans f).app (D.obj 1))
        ((horizontalCompleteFiltrationCochainDiagramNatTrans f).naturality
          (D.map' 0 1)) :=
  rfl

private noncomputable def functorMappingConeCompTriangleMap
    {F G : EInt ⥤ CochainComplex C ℤ} (η : F ⟶ G)
    {i j k : EInt} (a : i ⟶ j) (b : j ⟶ k) :
    functorMappingConeCompTriangle F a b ⟶
      functorMappingConeCompTriangle G a b :=
  Triangle.homMk _ _
    (CochainComplex.mappingCone.map
      (F.map a) (G.map a) (η.app i) (η.app j) (η.naturality a))
    (CochainComplex.mappingCone.map
      (F.map (a ≫ b)) (G.map (a ≫ b))
      (η.app i) (η.app k) (η.naturality (a ≫ b)))
    (CochainComplex.mappingCone.map
      (F.map b) (G.map b) (η.app j) (η.app k) (η.naturality b))
    (by
      dsimp [functorMappingConeCompTriangle]
      rw [← CochainComplex.mappingCone.map_comp,
        ← CochainComplex.mappingCone.map_comp]
      congr 1
      · simp
      · exact η.naturality b)
    (by
      dsimp [functorMappingConeCompTriangle]
      rw [← CochainComplex.mappingCone.map_comp,
        ← CochainComplex.mappingCone.map_comp]
      congr 1
      · exact η.naturality a
      · simp)
    (by
      have h := CochainComplex.mappingConeCompTriangle_mor₃_naturality
        (F.map a) (F.map b) (G.map a) (G.map b)
          (homMk₂ (η.app i) (η.app j) (η.app k)
            (η.naturality a) (η.naturality b))
      simpa [functorMappingConeCompTriangle] using h.symm)

/-- A bicomplex map induces a morphism between the triangulated spectral
objects of the complete horizontal filtrations. -/
noncomputable def horizontalCompleteFiltrationTriangulatedSpectralObjectMap
    (f : K ⟶ L) :
    horizontalCompleteFiltrationTriangulatedSpectralObject K ⟶
      horizontalCompleteFiltrationTriangulatedSpectralObject L where
  hom := Functor.whiskerRight
    (horizontalCompleteFiltrationMappingConeNatTrans f)
    (HomotopyCategory.quotient C (ComplexShape.up ℤ))
  comm {i j k} a b := by
    let F := horizontalCompleteFiltrationCochainDiagram K
    let G := horizontalCompleteFiltrationCochainDiagram L
    let η := horizontalCompleteFiltrationCochainDiagramNatTrans f
    let τ := functorMappingConeCompTriangleMap η a b
    have h := ((HomotopyCategory.quotient C
      (ComplexShape.up ℤ)).mapTriangle.map τ).comm₃
    simpa [F, G, η, τ,
      CategoryTheory.Triangulated.SpectralObject.δ,
      horizontalCompleteFiltrationTriangulatedSpectralObject,
      horizontalCompleteFiltrationMappingConeNatTrans,
      functorMappingConeCompTriangleMap] using h

@[simp]
theorem horizontalCompleteFiltrationTriangulatedSpectralObjectMap_hom_app
    (f : K ⟶ L) (D : ComposableArrows EInt 1) :
    (horizontalCompleteFiltrationTriangulatedSpectralObjectMap f).hom.app D =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((horizontalCompleteFiltrationMappingConeNatTrans f).app D) :=
  rfl

end HomologicalComplex₂.LegacyCoproduct

namespace HomologicalComplex₂.LegacyCoproduct

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)}

/-- A bicomplex map induces a morphism between the abelian spectral objects of
the complete horizontal filtrations. -/
noncomputable def horizontalCompleteFiltrationSpectralObjectMap (f : K ⟶ L) :
    horizontalCompleteFiltrationSpectralObject K ⟶
      horizontalCompleteFiltrationSpectralObject L :=
  (CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0) EInt).map
      (horizontalCompleteFiltrationTriangulatedSpectralObjectMap f)

end HomologicalComplex₂.LegacyCoproduct

end

namespace HomologicalComplex₂

/-- The original callable retains its bounded-coproduct model. -/
private noncomputable abbrev functorMappingConeCompTriangleMap := @LegacyCoproduct.functorMappingConeCompTriangleMap

end HomologicalComplex₂
