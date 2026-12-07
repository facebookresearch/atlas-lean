/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.MappedHorizontalProjection
public import MathlibExt.Algebra.Homology.CartanEilenberg.MappedTotalAugmentation
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality
public import MathlibExt.CategoryTheory.Abelian.Injective.AugmentedExactComparisonExistence
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The horizontal CE map in its original injective models

Unopping the actual horizontal quotient gives a map from the actual
row-homology injective resolution to the actual CE total. Its
coaugmentation is the original zero-degree homology inclusion followed
by the original total coaugmentation.

If the original cochain terms are injective, a comparison from that
row resolution to the original cochain complex exists. The native
augmented comparison homotopy shows that it computes the same map to
the CE total after every additive outer functor.
-/

@[expose] public noncomputable section

universe uC uD vC vD

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions Cᵒᵖ]
  {L : ChainComplex Cᵒᵖ ℕ} (P : CartanEilenbergResolution L)

/-- The unop of the actual row-homology projective resolution, with its original coaugmentation. -/
abbrev rowUnopInjectiveResolution (q : ℕ) : InjectiveResolution (unop (L.homology q)) :=
  projectiveResolutionUnopInj (P.cartanEilenbergVerticalHomologyResolution q)

/-- The actual CE total before applying the outer functor. -/
abbrev unopTotal : CochainComplex C ℕ := (P.bicomplex.total (.down ℕ)).unop

/-- The original total augmentation, unopped. -/
def unopTotalAugmentation : L.unop ⟶ P.unopTotal :=
  (HomologicalComplex.unopFunctor C (.down ℕ)).map P.totalAugmentation.op

/-- The actual horizontal chain quotient, unopped. -/
def unopHorizontalProjection : (P.rowUnopInjectiveResolution 0).cocomplex ⟶ P.unopTotal :=
  (HomologicalComplex.unopFunctor C (.down ℕ)).map P.bicomplex.horizontalProjection.op

/-- The original degree-zero homology coaugmentation of the resolved cochain complex. -/
def zeroHomologyCoaugmentation :
    (CochainComplex.single₀ C).obj (unop (L.homology 0)) ⟶ L.unop :=
  (single₀UnopIso (unop (L.homology 0))).hom ≫
    (HomologicalComplex.unopFunctor C (.down ℕ)).map (zeroHomologyAugmentation L).op

/-- The actual row and total coaugmentations agree on the horizontal projection. -/
@[reassoc]
lemma row_coaugmentation_comp_unopHorizontalProjection :
    (P.rowUnopInjectiveResolution 0).ι ≫ P.unopHorizontalProjection =
      P.zeroHomologyCoaugmentation ≫ P.unopTotalAugmentation := by
  have h := congrArg
    (fun f => (HomologicalComplex.unopFunctor C (.down ℕ)).map f.op)
      P.horizontalProjection_comp_rowHomologyAugmentation
  simpa only [rowUnopInjectiveResolution, projectiveResolutionUnopInj,
    cartanEilenbergVerticalHomologyResolution_π_zero, unopHorizontalProjection,
    zeroHomologyCoaugmentation, unopTotalAugmentation, op_comp, Functor.map_comp,
    Category.assoc] using
      congrArg (fun f => (single₀UnopIso (unop (L.homology 0))).hom ≫ f) h

/-- Every total term is injective: it is the unop of a finite coproduct of actual projective CE terms. -/
lemma unopTotal_injective (n : ℕ) : Injective (P.unopTotal.X n) := by
  let Fib := TotalFiber (.down ℕ) (.down ℕ) (.down ℕ) n
  letI : ∀ i : Fib, Projective ((P.bicomplex.X i.val.1).X i.val.2) :=
    fun i => P.bicomplex_projective i.val.1 i.val.2
  letI : Projective ((P.bicomplex.total (.down ℕ)).X n) := by
    change Projective (∐ fun i : Fib => (P.bicomplex.X i.val.1).X i.val.2)
    infer_instance
  change Injective (unop ((P.bicomplex.total (.down ℕ)).X n))
  infer_instance

/-- The native augmented comparison from the actual row resolution to the actual original injective-term complex. -/
def horizontalResolutionComparison (hL : ∀ n, Injective (L.unop.X n)) :
    {b : (P.rowUnopInjectiveResolution 0).cocomplex ⟶ L.unop //
      (P.rowUnopInjectiveResolution 0).ι ≫ b = P.zeroHomologyCoaugmentation} :=
  let J := P.rowUnopInjectiveResolution 0
  let h := exists_augmentedExactComparison J.ι P.zeroHomologyCoaugmentation
    J.exact₀ J.exact_succ hL (𝟙 _)
  ⟨h.choose, by simpa only [Functor.map_id, Category.id_comp] using h.choose_spec⟩

variable {D : Type uD} [Category.{vD} D] [Abelian D] (U : C ⥤ D) [U.Additive]

/-- Any actual row-to-original comparison over the original coaugmentation gives the same homology map to the
actual CE total. -/
lemma unopHorizontalProjection_homologyMap_eq
    (b : (P.rowUnopInjectiveResolution 0).cocomplex ⟶ L.unop)
    (hb : (P.rowUnopInjectiveResolution 0).ι ≫ b = P.zeroHomologyCoaugmentation)
    (n : ℕ) :
    HomologicalComplex.homologyMap
        ((U.mapHomologicalComplex (.up ℕ)).map P.unopHorizontalProjection) n =
      HomologicalComplex.homologyMap ((U.mapHomologicalComplex (.up ℕ)).map b) n ≫
        HomologicalComplex.homologyMap
          ((U.mapHomologicalComplex (.up ℕ)).map P.unopTotalAugmentation) n := by
  let J := P.rowUnopInjectiveResolution 0
  have ha : J.ι ≫ P.unopHorizontalProjection = J.ι ≫ (b ≫ P.unopTotalAugmentation) := by
    rw [P.row_coaugmentation_comp_unopHorizontalProjection, ← Category.assoc, hb]
  simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp] using
    augmentedExactComparison_homologyMap_eq U J.ι J.exact₀ J.exact_succ
      P.unopTotal_injective P.unopHorizontalProjection (b ≫ P.unopTotalAugmentation) ha n

/-- The native finite-total comparison in cochain orientation. -/
def mappedUnopTotalIso :
    (U.mapHomologicalComplex (.up ℕ)).obj P.unopTotal ≅
      ((mapBicomplex U.op P.bicomplex).total (.down ℕ)).unop :=
  ((HomologicalComplex.unopFunctor D (.down ℕ)).mapIso
    (firstQuadrantMapTotalIso U.op P.bicomplex).op).symm

/-- The native split-row homology comparison in cochain orientation. -/
def mappedUnopRowHomologyIso (q : ℕ) :
    (U.mapHomologicalComplex (.up ℕ)).obj (P.rowUnopInjectiveResolution q).cocomplex ≅
      ((mapBicomplex U.op P.bicomplex).verticalHomologyComplex q).unop :=
  (HomologicalComplex.unopFunctor D (.down ℕ)).mapIso
    (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting U.op).op

/-- The horizontal projection of the actual mapped CE bicomplex, starting in the actual mapped row resolution. -/
def mappedUnopHorizontalProjection :
    (U.mapHomologicalComplex (.up ℕ)).obj (P.rowUnopInjectiveResolution 0).cocomplex ⟶
      ((mapBicomplex U.op P.bicomplex).total (.down ℕ)).unop :=
  (P.mappedUnopRowHomologyIso U 0).hom ≫
    (HomologicalComplex.unopFunctor D (.down ℕ)).map
      (mapBicomplex U.op P.bicomplex).horizontalProjection.op

/-- The mapped CE horizontal projection is the original horizontal projection followed by the native total
comparison. -/
@[reassoc]
lemma mappedUnopHorizontalProjection_eq :
    P.mappedUnopHorizontalProjection U =
      (U.mapHomologicalComplex (.up ℕ)).map P.unopHorizontalProjection ≫
        (P.mappedUnopTotalIso U).hom := by
  let V := HomologicalComplex.unopFunctor D (.down ℕ)
  let e := firstQuadrantMapTotalIso U.op P.bicomplex
  apply (cancel_mono (V.map e.hom.op)).1
  have h := congrArg (fun f => V.map f.op)
    (horizontalProjection_map U.op P.bicomplex P.rowComplexSplitting)
  simpa only [mappedUnopHorizontalProjection, mappedUnopRowHomologyIso,
    mappedUnopTotalIso, unopHorizontalProjection, Iso.symm_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Iso.op_inv, Iso.op_hom, op_comp, Functor.map_comp,
    Category.assoc, ← Functor.map_comp, ← op_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id] using h

/-- The same native total comparison carries the original total coaugmentation to the actual mapped CE total
coaugmentation. -/
@[reassoc]
lemma mappedUnopTotalAugmentation_eq :
    (HomologicalComplex.unopFunctor D (.down ℕ)).map (P.mappedTotalAugmentation U.op).op =
      (U.mapHomologicalComplex (.up ℕ)).map P.unopTotalAugmentation ≫
        (P.mappedUnopTotalIso U).hom := by
  let V := HomologicalComplex.unopFunctor D (.down ℕ)
  let e := firstQuadrantMapTotalIso U.op P.bicomplex
  apply (cancel_mono (V.map e.hom.op)).1
  have h := congrArg (fun f => V.map f.op)
    (P.firstQuadrantMapTotalIso_comp_mappedTotalAugmentation U.op)
  simpa only [mappedUnopTotalIso, unopTotalAugmentation, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapIso_hom, Iso.op_inv, Iso.op_hom,
    op_comp, Functor.map_comp, Category.assoc, ← Functor.map_comp, ← op_comp,
    Iso.hom_inv_id, Functor.map_id, Category.comp_id] using h

/-- The actual mapped horizontal CE projection is computed by any actual row-to-original augmented comparison
followed by this same mapped total coaugmentation. -/
lemma mappedUnopHorizontalProjection_homologyMap_eq
    (b : (P.rowUnopInjectiveResolution 0).cocomplex ⟶ L.unop)
    (hb : (P.rowUnopInjectiveResolution 0).ι ≫ b = P.zeroHomologyCoaugmentation)
    (n : ℕ) :
    HomologicalComplex.homologyMap (P.mappedUnopHorizontalProjection U) n =
      HomologicalComplex.homologyMap ((U.mapHomologicalComplex (.up ℕ)).map b) n ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.unopFunctor D (.down ℕ)).map
            (P.mappedTotalAugmentation U.op).op) n := by
  rw [P.mappedUnopHorizontalProjection_eq U, HomologicalComplex.homologyMap_comp,
    P.unopHorizontalProjection_homologyMap_eq U b hb n,
    P.mappedUnopTotalAugmentation_eq U, HomologicalComplex.homologyMap_comp]
  simp only [Category.assoc]

end HomologicalComplex.CartanEilenbergResolution
