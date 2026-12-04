/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantFiltrationNaturality
public import MathlibExt.Algebra.Homology.FirstQuadrantSpectralObject
public import MathlibExt.Algebra.Homology.PartialTotalEIntFiltration
public import MathlibExt.Algebra.Homology.PartialTotalSpectralObject
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public meta import Lean.Elab.Tactic.Omega

/-!
# Filtration and triangulated packaging of the canonical completed partial totals

The completed diagram is the existing partialTotalEIntFiltration: zero at bottom and
negative finite cuts, the partial total at nonnegative cuts, and the full total at top.
Its maps to top package it as a filtration by subcomplexes. Precomposing the native
mapping-cone spectral object constructs its triangulated spectral object already in a
preadditive category with finite coproducts. The abelian homology object is the canonical
partialTotalSpectralObject, with the same actual signed cone connecting maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The actual completed partial-total map to the full total at the top index. -/
noncomputable def partialTotalEIntFiltrationι (i : EInt) :
    K.partialTotalEIntFiltration.obj i ⟶ K.total (ComplexShape.down ℕ) :=
  K.partialTotalEIntFiltration.map (homOfLE (show i ≤ ⊤ from le_top)) ≫
    (eqToIso K.partialTotalEIntFiltration_obj_top).hom

/-- Every completed stage inclusion is monic in the canonical diagram. -/
instance partialTotalEIntFiltrationι_mono (i : EInt) :
    Mono (partialTotalEIntFiltrationι K i) := by
  dsimp only [partialTotalEIntFiltrationι]
  induction i using WithBotTop.rec with
  | bot =>
      have hz : IsZero (K.partialTotalEIntFiltration.obj (⊥ : EInt)) := by
        rw [K.partialTotalEIntFiltration_obj_bot]
        exact isZero_zero _
      exact hz.mono _
  | top =>
      have hid : homOfLE (show (⊤ : EInt) ≤ ⊤ from le_top) = 𝟙 (⊤ : EInt) :=
        Subsingleton.elim _ _
      rw [hid, CategoryTheory.Functor.map_id]
      infer_instance
  | coe a =>
      by_cases ha : 0 ≤ a
      · have hmap : K.partialTotalEIntFiltration.map
            (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) =
              CategoryTheory.Functor.nonnegativeIntToTopMap K.partialTotalFunctor
                (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a := by
          simpa only [partialTotalEIntFiltration] using
            CategoryTheory.Functor.nonnegativeEIntExtension_map_to_top
              K.partialTotalFunctor (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a
        rw [hmap, CategoryTheory.Functor.nonnegativeIntToTopMap_of_nonneg _ _ _ a ha,
          K.partialTotalToTotal_app]
        have hleft : Mono
            ((CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).hom) :=
          inferInstance
        have hpartial : Mono (K.partialTotalι a.toNat) := K.partialTotalι_mono a.toNat
        have htop : Mono ((eqToIso K.partialTotalEIntFiltration_obj_top).hom) :=
          inferInstance
        exact CategoryTheory.mono_comp' (CategoryTheory.mono_comp' hleft hpartial) htop
      · have hz := CategoryTheory.Functor.isZero_nonnegativeIntObj_of_neg
          K.partialTotalFunctor a (by omega)
        exact hz.mono _

omit [HasZeroObject C] in
/-- Completed stage maps commute with the canonical map to the full total. -/
@[reassoc]
theorem partialTotalEIntFiltration_map_comp_ι {i j : EInt} (h : i ≤ j) :
    K.partialTotalEIntFiltration.map (homOfLE h) ≫
        partialTotalEIntFiltrationι K j =
      partialTotalEIntFiltrationι K i := by
  dsimp only [partialTotalEIntFiltrationι]
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

/-- The canonical completed partial totals, packaged as an EInt-indexed filtration. -/
noncomputable def horizontalCompleteTotalFiltration :
    CategoryTheory.Filtration (K.total (ComplexShape.down ℕ)) EInt where
  toMonoOver :=
    { obj := fun i => MonoOver.mk (partialTotalEIntFiltrationι K i)
        (hf := partialTotalEIntFiltrationι_mono K i)
      map := fun {_ _} f => MonoOver.homMk (K.partialTotalEIntFiltration.map f)
        (partialTotalEIntFiltration_map_comp_ι K (leOfHom f))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }

/-- The completed filtration's underlying diagram is exactly the canonical EInt extension. -/
@[simp]
theorem horizontalCompleteTotalFiltration_diagram_eq :
    (horizontalCompleteTotalFiltration K).diagram = K.partialTotalEIntFiltration := rfl

/-- The packaged completed stage is the canonical EInt-extension object. -/
@[simp]
theorem horizontalCompleteTotalFiltration_diagram_obj (i : EInt) :
    (horizontalCompleteTotalFiltration K).diagram.obj i = K.partialTotalEIntFiltration.obj i := rfl

/-- The completed subobject carrier is the canonical EInt-extension object. -/
@[simp]
theorem horizontalCompleteTotalFiltration_toMonoOver_obj_left (i : EInt) :
    ((horizontalCompleteTotalFiltration K).toMonoOver.obj i).obj.left =
      K.partialTotalEIntFiltration.obj i := rfl

/-- The completed packaged transition is the canonical EInt-extension map. -/
theorem horizontalCompleteTotalFiltration_diagram_map {i j : EInt} (h : i ≤ j) :
    (horizontalCompleteTotalFiltration K).diagram.map (homOfLE h) =
      K.partialTotalEIntFiltration.map (homOfLE h) := rfl

/-- The completed filtration inclusion is its existing map to the full total. -/
@[simp]
theorem horizontalCompleteTotalFiltration_ι_app (i : EInt) :
    (horizontalCompleteTotalFiltration K).ι.app i =
      partialTotalEIntFiltrationι K i := rfl

/-- At a nonnegative finite cut a, degree n is the full total whenever n≤a.toNat.
The comparison uses the canonical finite-stage chart and the explicit degreewise retraction. -/
noncomputable def partialTotalEIntFiltrationXIsoOfLE
    (a : ℤ) (ha : 0 ≤ a) (n : ℕ) (h : n ≤ a.toNat) :
    (K.partialTotalEIntFiltration.obj (a : EInt)).X n ≅
      (K.total (ComplexShape.down ℕ)).X n := by
  let e : K.partialTotalEIntFiltration.obj (a : EInt) ≅ K.partialTotal a.toNat :=
    CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha
  exact (HomologicalComplex.eval C (ComplexShape.down ℕ) n).mapIso e ≪≫
    partialTotalXIsoOfLE K a.toNat n h

/-- Regrading the canonical completed diagram by n↦−n gives its cochain diagram. -/
noncomputable def horizontalCompleteFiltrationCochainDiagram : EInt ⥤ CochainComplex C ℤ :=
  K.partialTotalEIntFiltration ⋙ ComplexShape.embeddingDownNat.extendFunctor C

/-- The native mapping-cone spectral object precomposed with the actual completed diagram.
This construction requires preadditivity and finite coproducts, without abelianity. -/
noncomputable def horizontalCompleteFiltrationTriangulatedSpectralObject :
    CategoryTheory.Triangulated.SpectralObject (HomotopyCategory C (ComplexShape.up ℤ)) EInt :=
  (HomotopyCategory.spectralObjectMappingCone C).precomp
    (horizontalCompleteFiltrationCochainDiagram K)

end HomologicalComplex₂

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The canonical completed spectral object's connecting map is induced by the actual cone
composition triangle, in degrees n,n' with n+1=n' and its native cone sign convention. -/
theorem partialTotalSpectralObject_δ
    {i j k : EInt} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (h : n + 1 = n') :
    K.partialTotalSpectralObject.δ f g n n' h =
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
          (CochainComplex.mappingConeCompTriangle
            ((horizontalCompleteFiltrationCochainDiagram K).map f)
            ((horizontalCompleteFiltrationCochainDiagram K).map g))) n n' h := by
  let G := horizontalCompleteFiltrationCochainDiagram K
  let S := HomotopyCategory.spectralObjectMappingCone C
  have hδ : (S.precomp G).δ f g =
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (G.map f) (G.map g))).mor₃ := by
    change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (CochainComplex.mappingCone.map (G.map g) (G.map g) (𝟙 _) (𝟙 _)
          (by simp only [Category.id_comp, Category.comp_id])) ≫
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
          (CochainComplex.mappingConeCompTriangle (G.map f) (G.map g))).mor₃ ≫
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          (CochainComplex.mappingCone.map (G.map f) (G.map f) (𝟙 _) (𝟙 _)
            (by simp only [Category.id_comp, Category.comp_id])))⟦(1 : ℤ)⟧' = _
    let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
    have hIdG : Q.map (𝟙 (CochainComplex.mappingCone (G.map g))) =
        𝟙 (Q.obj (CochainComplex.mappingCone (G.map g))) := Q.map_id _
    have hIdF : Q.map (𝟙 (CochainComplex.mappingCone (G.map f))) =
        𝟙 (Q.obj (CochainComplex.mappingCone (G.map f))) := Q.map_id _
    have hShift : (𝟙 (Q.obj (CochainComplex.mappingCone (G.map f))))⟦(1 : ℤ)⟧' =
        𝟙 ((Q.obj (CochainComplex.mappingCone (G.map f)))⟦(1 : ℤ)⟧) :=
      (shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)).map_id _
    rw [CochainComplex.mappingCone.map_id, CochainComplex.mappingCone.map_id]
    change Q.map (𝟙 (CochainComplex.mappingCone (G.map g))) ≫
      (Q.mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (G.map f) (G.map g))).mor₃ ≫
      (Q.map (𝟙 (CochainComplex.mappingCone (G.map f))))⟦(1 : ℤ)⟧' = _
    erw [hIdG, hIdF, hShift, Category.id_comp, Category.comp_id]
  have hδ' : K.partialTotalHomotopySpectralObject.δ f g =
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle
          ((horizontalCompleteFiltrationCochainDiagram K).map f)
          ((horizontalCompleteFiltrationCochainDiagram K).map g))).mor₃ := by
    simpa only [S, G, partialTotalHomotopySpectralObject, partialTotalCochainFiltration,
      horizontalCompleteFiltrationCochainDiagram] using hδ
  dsimp only [partialTotalSpectralObject]
  rw [CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctor_δ
    (X := K.partialTotalHomotopySpectralObject)
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0) f g n n' h]
  dsimp only [CategoryTheory.Functor.homologySequenceδ,
    CategoryTheory.Triangulated.SpectralObject.triangle]
  rw [hδ']
  simp only [CategoryTheory.Pretriangulated.Triangle.mk]
  rfl

end HomologicalComplex₂

end
