/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.Order.WithBotTop
public import MathlibExt.Algebra.Homology.MappingConeCokernelConnecting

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

The original bounded-coproduct filtration is retained separately in
`HomologicalComplex₂.LegacyCoproduct`, with its original stage objects, maps
and endpoints. No equality between the distinct chosen stage presentations
is postulated; canonical Main definitions remain the primary model.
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
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))

/-- The zero subcomplex of the total complex. -/
noncomputable def horizontalCompleteFilteredTotalZeroMonoOver :
    MonoOver (K.total (ComplexShape.down ℕ)) :=
  MonoOver.mk
    (0 : (HomologicalComplex.zero : ChainComplex C ℕ) ⟶
      K.total (ComplexShape.down ℕ))
    (hf := { right_cancellation := fun g h _ =>
      HomologicalComplex.isZero_zero.eq_of_tgt g h })

/-- The subcomplex at an extended filtration index.  Bottom and negative
finite indices give zero, nonnegative indices give the corresponding finite
stage, and top gives the full total complex. -/
noncomputable def horizontalCompleteFilteredTotalMonoOver (i : EInt) :
    MonoOver (K.total (ComplexShape.down ℕ)) :=
  WithBotTop.rec
    (horizontalCompleteFilteredTotalZeroMonoOver K)
    (fun a => if 0 ≤ a then
      (horizontalTotalFiltration K).toMonoOver.obj a.toNat
    else horizontalCompleteFilteredTotalZeroMonoOver K)
    (MonoOver.mk (𝟙 (K.total (ComplexShape.down ℕ)))) i

/-- The chain complex at an extended horizontal-filtration index. -/
abbrev horizontalCompleteFilteredTotalComplex (i : EInt) :
    ChainComplex C ℕ :=
  (horizontalCompleteFilteredTotalMonoOver K i).obj.left

/-- The inclusion of an extended filtration stage into the total complex. -/
abbrev horizontalCompleteFilteredTotalToTotal (i : EInt) :
    horizontalCompleteFilteredTotalComplex K i ⟶
      K.total (ComplexShape.down ℕ) :=
  (horizontalCompleteFilteredTotalMonoOver K i).arrow

/-- The morphism of subcomplexes induced by an inequality of extended
filtration indices. -/
noncomputable def horizontalCompleteFilteredTotalMonoOverMap
    {i j : EInt} (h : i ≤ j) :
    horizontalCompleteFilteredTotalMonoOver K i ⟶
      horizontalCompleteFilteredTotalMonoOver K j := by
  induction i using WithBotTop.rec with
  | bot =>
      change horizontalCompleteFilteredTotalZeroMonoOver K ⟶ _
      refine MonoOver.homMk 0 ?_
      simp [horizontalCompleteFilteredTotalZeroMonoOver]
  | coe a =>
      induction j using WithBotTop.rec with
      | bot => simp at h
      | coe b =>
          have hab : a ≤ b := by simpa using h
          by_cases ha : 0 ≤ a
          · have hb : 0 ≤ b := ha.trans hab
            change (if 0 ≤ a then
                (horizontalTotalFiltration K).toMonoOver.obj a.toNat
              else horizontalCompleteFilteredTotalZeroMonoOver K) ⟶
                (if 0 ≤ b then
                  (horizontalTotalFiltration K).toMonoOver.obj b.toNat
                else horizontalCompleteFilteredTotalZeroMonoOver K)
            rw [ite_eq_left ha, ite_eq_left hb]
            exact MonoOver.homMk
              (horizontalFilteredTotalComplexMap K
                (Int.toNat_le_toNat hab))
              (horizontalFilteredTotalComplexMap_toTotal K
                (Int.toNat_le_toNat hab))
          · change (if 0 ≤ a then
                (horizontalTotalFiltration K).toMonoOver.obj a.toNat
              else horizontalCompleteFilteredTotalZeroMonoOver K) ⟶
                (if 0 ≤ b then
                  (horizontalTotalFiltration K).toMonoOver.obj b.toNat
                else horizontalCompleteFilteredTotalZeroMonoOver K)
            rw [ite_eq_right ha]
            refine MonoOver.homMk 0 ?_
            simp [horizontalCompleteFilteredTotalZeroMonoOver]
      | top =>
          by_cases ha : 0 ≤ a
          · change (if 0 ≤ a then
                (horizontalTotalFiltration K).toMonoOver.obj a.toNat
              else horizontalCompleteFilteredTotalZeroMonoOver K) ⟶
                MonoOver.mk (𝟙 (K.total (ComplexShape.down ℕ)))
            rw [ite_eq_left ha]
            refine MonoOver.homMk
              (horizontalFilteredTotalComplexToTotal K a.toNat) ?_
            change horizontalFilteredTotalComplexToTotal K a.toNat ≫
                𝟙 _ = horizontalFilteredTotalComplexToTotal K a.toNat
            simp
          · change (if 0 ≤ a then
                (horizontalTotalFiltration K).toMonoOver.obj a.toNat
              else horizontalCompleteFilteredTotalZeroMonoOver K) ⟶
                MonoOver.mk (𝟙 (K.total (ComplexShape.down ℕ)))
            rw [ite_eq_right ha]
            refine MonoOver.homMk 0 ?_
            simp [horizontalCompleteFilteredTotalZeroMonoOver]
  | top =>
      have hj : j = ⊤ := top_le_iff.mp h
      subst j
      exact 𝟙 _

/-- The underlying chain map between two extended filtration stages. -/
noncomputable def horizontalCompleteFilteredTotalMap
    {i j : EInt} (h : i ≤ j) :
    horizontalCompleteFilteredTotalComplex K i ⟶
      horizontalCompleteFilteredTotalComplex K j :=
  (horizontalCompleteFilteredTotalMonoOverMap K h).hom.left

@[reassoc]
theorem horizontalCompleteFilteredTotalMap_toTotal
    {i j : EInt} (h : i ≤ j) :
    horizontalCompleteFilteredTotalMap K h ≫
        horizontalCompleteFilteredTotalToTotal K j =
      horizontalCompleteFilteredTotalToTotal K i :=
  MonoOver.w (horizontalCompleteFilteredTotalMonoOverMap K h)

/-- The complete extended-integer horizontal filtration. -/
noncomputable def horizontalCompleteTotalFiltration :
    CategoryTheory.Filtration (K.total (ComplexShape.down ℕ)) EInt where
  toMonoOver :=
    { obj := horizontalCompleteFilteredTotalMonoOver K
      map := fun {i j} f =>
        horizontalCompleteFilteredTotalMonoOverMap K (leOfHom f)
      map_id := by
        intro i
        apply Subsingleton.elim
      map_comp := by
        intro i j k f g
        apply Subsingleton.elim }

@[simp]
theorem horizontalCompleteFilteredTotalComplex_bot :
    horizontalCompleteFilteredTotalComplex K ⊥ =
      (HomologicalComplex.zero : ChainComplex C ℕ) :=
  rfl

@[simp]
theorem horizontalCompleteFilteredTotalComplex_top :
    horizontalCompleteFilteredTotalComplex K ⊤ =
      K.total (ComplexShape.down ℕ) :=
  rfl

theorem horizontalCompleteFilteredTotalComplex_coe_of_nonneg
    (a : ℤ) (ha : 0 ≤ a) :
    horizontalCompleteFilteredTotalComplex K (a : EInt) =
      horizontalFilteredTotalComplex K a.toNat := by
  change (if 0 ≤ a then
      (horizontalTotalFiltration K).toMonoOver.obj a.toNat
    else horizontalCompleteFilteredTotalZeroMonoOver K).obj.left = _
  rw [ite_eq_left ha]
  exact horizontalTotalFiltration_diagram_obj K a.toNat

theorem horizontalCompleteFilteredTotalComplex_coe_of_neg
    (a : ℤ) (ha : a < 0) :
    horizontalCompleteFilteredTotalComplex K (a : EInt) =
      (HomologicalComplex.zero : ChainComplex C ℕ) := by
  have hna : ¬0 ≤ a := by omega
  change (if 0 ≤ a then
      (horizontalTotalFiltration K).toMonoOver.obj a.toNat
    else horizontalCompleteFilteredTotalZeroMonoOver K).obj.left = _
  rw [ite_eq_right hna]
  rfl

@[simp]
theorem horizontalCompleteFilteredTotalToTotal_top :
    horizontalCompleteFilteredTotalToTotal K ⊤ = 𝟙 _ :=
  rfl

@[simp]
theorem horizontalCompleteTotalFiltration_diagram_obj (i : EInt) :
    (horizontalCompleteTotalFiltration K).diagram.obj i =
      horizontalCompleteFilteredTotalComplex K i :=
  rfl

theorem horizontalCompleteTotalFiltration_diagram_map
    {i j : EInt} (h : i ≤ j) :
    (horizontalCompleteTotalFiltration K).diagram.map (homOfLE h) =
      horizontalCompleteFilteredTotalMap K h :=
  rfl

@[simp]
theorem horizontalCompleteTotalFiltration_ι_app (i : EInt) :
    (horizontalCompleteTotalFiltration K).ι.app i =
      horizontalCompleteFilteredTotalToTotal K i :=
  rfl

/-- A nonnegative finite complete-filtration stage is already the full total
in every total degree not exceeding that stage. -/
noncomputable def horizontalCompleteFilteredTotalEvalIsoOfLE
    (a : ℤ) (ha : 0 ≤ a) (n : ℕ) (h : n ≤ a.toNat) :
    (horizontalCompleteFilteredTotalComplex K (a : EInt)).X n ≅
      (K.total (ComplexShape.down ℕ)).X n :=
  (HomologicalComplex.eval C (ComplexShape.down ℕ) n).mapIso
      (eqToIso (horizontalCompleteFilteredTotalComplex_coe_of_nonneg K a ha)) ≪≫
    horizontalFilteredTotalIsoOfLE K a.toNat n h

/-- The complete filtration diagram reindexed as integer cochain complexes. -/
noncomputable def horizontalCompleteFiltrationCochainDiagram :
    EInt ⥤ CochainComplex C ℤ :=
  (horizontalCompleteTotalFiltration K).diagram ⋙
    ComplexShape.embeddingDownNat.extendFunctor C

/-- Mapping-cone composition triangle for the images under a functor.  Its
middle object uses `F.map (f ≫ g)` literally, matching the functor on
composable arrows; it is canonically isomorphic to the usual triangle whose
middle map is `F.map f ≫ F.map g`. -/
noncomputable def functorMappingConeCompTriangle
    (F : EInt ⥤ CochainComplex C ℤ)
    {X Y Z : EInt} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Triangle (CochainComplex C ℤ) :=
  Triangle.mk
    (CochainComplex.mappingCone.map (F.map f) (F.map (f ≫ g)) (𝟙 _)
      (F.map g) (by simp [F.map_comp]))
    (CochainComplex.mappingCone.map (F.map (f ≫ g)) (F.map g) (F.map f)
      (𝟙 _) (by simp [F.map_comp]))
    ((CochainComplex.mappingCone.triangle (F.map g)).mor₃ ≫
      (CochainComplex.mappingCone.inr (F.map f))⟦1⟧')

/-- Mapping-cone functor on arrows of the complete filtration, normalized so
its object is definitionally the cone of the mapped filtration morphism. -/
noncomputable def horizontalCompleteFiltrationMappingConeFunctor :
    ComposableArrows EInt 1 ⥤ CochainComplex C ℤ where
  obj D := CochainComplex.mappingCone
    ((horizontalCompleteFiltrationCochainDiagram K).map (D.map' 0 1))
  map {X Y} φ :=
    CochainComplex.mappingCone.map
      ((horizontalCompleteFiltrationCochainDiagram K).map (X.map' 0 1))
      ((horizontalCompleteFiltrationCochainDiagram K).map (Y.map' 0 1))
      ((horizontalCompleteFiltrationCochainDiagram K).map (φ.app 0))
      ((horizontalCompleteFiltrationCochainDiagram K).map (φ.app 1)) (by
        rw [← (horizontalCompleteFiltrationCochainDiagram K).map_comp,
          ← (horizontalCompleteFiltrationCochainDiagram K).map_comp]
        apply (horizontalCompleteFiltrationCochainDiagram K).congr_map
        have hφ := naturality' φ 0 1
        change X.map' 0 1 ≫ φ.app 1 = φ.app 0 ≫ Y.map' 0 1 at hφ
        exact hφ)
  map_id D := by
    dsimp
    simpa using CochainComplex.mappingCone.map_id
      ((horizontalCompleteFiltrationCochainDiagram K).map (D.map' 0 1))
  map_comp φ ψ := by
    dsimp
    rw [← CochainComplex.mappingCone.map_comp]
    simp

set_option backward.defeqAttrib.useBackward true in
/-- The mapping-cone spectral object of the complete horizontal filtration. -/
noncomputable def horizontalCompleteFiltrationTriangulatedSpectralObject :
    CategoryTheory.Triangulated.SpectralObject
      (HomotopyCategory C (ComplexShape.up ℤ)) EInt where
  ω₁ :=
    horizontalCompleteFiltrationMappingConeFunctor K ⋙
      HomotopyCategory.quotient C (ComplexShape.up ℤ)
  δ'.app D := ((HomotopyCategory.quotient C
    (ComplexShape.up ℤ)).mapTriangle.obj
      (functorMappingConeCompTriangle
        (horizontalCompleteFiltrationCochainDiagram K)
        (D.map' 0 1) (D.map' 1 2))).mor₃
  δ'.naturality D₁ D₂ φ := by
    obtain ⟨_, _, _, f₁, g₁, rfl⟩ := ComposableArrows.mk₂_surjective D₁
    obtain ⟨_, _, _, f₂, g₂, rfl⟩ := ComposableArrows.mk₂_surjective D₂
    let F := horizontalCompleteFiltrationCochainDiagram K
    let φ' : mk₂ (F.map f₁) (F.map g₁) ⟶ mk₂ (F.map f₂) (F.map g₂) :=
      homMk₂ (F.map (φ.app 0)) (F.map (φ.app 1)) (F.map (φ.app 2))
        (by
          change F.map f₁ ≫ F.map (φ.app 1) = F.map (φ.app 0) ≫ F.map f₂
          rw [← F.map_comp, ← F.map_comp]
          apply F.congr_map
          have hφ := naturality' φ 0 1
          change f₁ ≫ φ.app 1 = φ.app 0 ≫ f₂ at hφ
          exact hφ)
        (by
          change F.map g₁ ≫ F.map (φ.app 2) = F.map (φ.app 1) ≫ F.map g₂
          rw [← F.map_comp, ← F.map_comp]
          apply F.congr_map
          have hφ := naturality' φ 1 2
          change g₁ ≫ φ.app 2 = φ.app 1 ≫ g₂ at hφ
          exact hφ)
    have eq := CochainComplex.mappingConeCompTriangle_mor₃_naturality
      (F.map f₁) (F.map g₁) (F.map f₂) (F.map g₂) φ'
    dsimp [F, φ', ComposableArrows.Precomp.map,
      horizontalCompleteFiltrationMappingConeFunctor,
      functorMappingConeCompTriangle] at eq ⊢
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    simp [eq]
  distinguished' D := by
    obtain ⟨_, _, _, f, g, rfl⟩ := ComposableArrows.mk₂_surjective D
    let F := horizontalCompleteFiltrationCochainDiagram K
    let hfg := F.map_comp f g
    let e₂ :
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
            (CochainComplex.mappingCone (F.map (f ≫ g))) ≅
          (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
            (CochainComplex.mappingCone (F.map f ≫ F.map g)) :=
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapIso
        (CochainComplex.mappingCone.isoOfHomEq (C := C) hfg)
    refine isomorphic_distinguished _
      (HomotopyCategory.mappingConeCompTriangleh_distinguished
        (F.map f) (F.map g)) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _) e₂ (Iso.refl _) ?_ ?_ ?_
    · have hc := CochainComplex.mappingCone.map_comp_isoOfHomEq
        (F.map f) (𝟙 _) (F.map g) hfg
        (by simp [hfg]) (by simp)
      have hQ := (HomotopyCategory.quotient C
        (ComplexShape.up ℤ)).congr_map hc
      simpa [F, e₂, horizontalCompleteFiltrationMappingConeFunctor,
        functorMappingConeCompTriangle,
        CochainComplex.mappingConeCompTriangle,
        CochainComplex.mappingConeCompTriangleh,
        ComposableArrows.Precomp.map, ← Functor.map_comp] using hQ
    · have hc := (CochainComplex.mappingCone.isoOfHomEq_hom_comp_map
        (F.map g) (F.map f) (𝟙 _) hfg
        (by simp [hfg]) (by simp)).symm
      have hQ := (HomotopyCategory.quotient C
        (ComplexShape.up ℤ)).congr_map hc
      simpa [F, e₂, horizontalCompleteFiltrationMappingConeFunctor,
        functorMappingConeCompTriangle,
        CochainComplex.mappingConeCompTriangle,
        CochainComplex.mappingConeCompTriangleh,
        ComposableArrows.Precomp.map, ← Functor.map_comp] using hQ
    · simp [F, horizontalCompleteFiltrationMappingConeFunctor,
        functorMappingConeCompTriangle,
        CochainComplex.mappingConeCompTriangle,
        CochainComplex.mappingConeCompTriangleh,
        ComposableArrows.Precomp.map]

end HomologicalComplex₂.LegacyCoproduct

namespace HomologicalComplex₂.LegacyCoproduct

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))

/-- The abelian spectral object of the complete horizontal filtration. -/
noncomputable def horizontalCompleteFiltrationSpectralObject :
    CategoryTheory.Abelian.SpectralObject C EInt :=
  (horizontalCompleteFiltrationTriangulatedSpectralObject K).mapHomologicalFunctor
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)

/-- The connecting morphism of the complete-filtration spectral object is
definitionally the connecting morphism of the standard mapping-cone
composition triangle on the two mapped filtration arrows. -/
theorem horizontalCompleteFiltrationSpectralObject_δ
    {i j k : EInt} (f : i ⟶ j) (g : j ⟶ k)
    (n n' : ℤ) (h : n + 1 = n') :
    (horizontalCompleteFiltrationSpectralObject K).δ f g n n' h =
      (HomotopyCategory.homologyFunctor C
        (ComplexShape.up ℤ) 0).homologySequenceδ
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
            (CochainComplex.mappingConeCompTriangle
              ((horizontalCompleteFiltrationCochainDiagram K).map f)
              ((horizontalCompleteFiltrationCochainDiagram K).map g)))
          n n' h := by
  rfl

end HomologicalComplex₂.LegacyCoproduct

end

namespace HomologicalComplex₂

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev functorMappingConeCompTriangle := @LegacyCoproduct.functorMappingConeCompTriangle

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFilteredTotalComplex := @LegacyCoproduct.horizontalCompleteFilteredTotalComplex

/-- The original callable retains its bounded-coproduct model. -/
@[simp]
abbrev horizontalCompleteFilteredTotalComplex_bot := @LegacyCoproduct.horizontalCompleteFilteredTotalComplex_bot

/-- The original callable retains its bounded-coproduct model. -/
abbrev horizontalCompleteFilteredTotalComplex_coe_of_neg := @LegacyCoproduct.horizontalCompleteFilteredTotalComplex_coe_of_neg

/-- The original callable retains its bounded-coproduct model. -/
abbrev horizontalCompleteFilteredTotalComplex_coe_of_nonneg := @LegacyCoproduct.horizontalCompleteFilteredTotalComplex_coe_of_nonneg

/-- The original callable retains its bounded-coproduct model. -/
@[simp]
abbrev horizontalCompleteFilteredTotalComplex_top := @LegacyCoproduct.horizontalCompleteFilteredTotalComplex_top

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFilteredTotalEvalIsoOfLE := @LegacyCoproduct.horizontalCompleteFilteredTotalEvalIsoOfLE

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFilteredTotalMap := @LegacyCoproduct.horizontalCompleteFilteredTotalMap

/-- The original callable retains its bounded-coproduct model. -/
@[reassoc]
abbrev horizontalCompleteFilteredTotalMap_toTotal := @LegacyCoproduct.horizontalCompleteFilteredTotalMap_toTotal

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFilteredTotalMonoOver := @LegacyCoproduct.horizontalCompleteFilteredTotalMonoOver

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFilteredTotalMonoOverMap := @LegacyCoproduct.horizontalCompleteFilteredTotalMonoOverMap

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFilteredTotalToTotal := @LegacyCoproduct.horizontalCompleteFilteredTotalToTotal

/-- The original callable retains its bounded-coproduct model. -/
@[simp]
abbrev horizontalCompleteFilteredTotalToTotal_top := @LegacyCoproduct.horizontalCompleteFilteredTotalToTotal_top

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFilteredTotalZeroMonoOver := @LegacyCoproduct.horizontalCompleteFilteredTotalZeroMonoOver

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFiltrationMappingConeFunctor := @LegacyCoproduct.horizontalCompleteFiltrationMappingConeFunctor

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalCompleteFiltrationSpectralObject := @LegacyCoproduct.horizontalCompleteFiltrationSpectralObject

/-- The original callable retains its bounded-coproduct model. -/
abbrev horizontalCompleteFiltrationSpectralObject_δ := @LegacyCoproduct.horizontalCompleteFiltrationSpectralObject_δ

end HomologicalComplex₂
