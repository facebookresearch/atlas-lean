/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnectingTransformations

/-!
# Bivariant coefficient composition for mixed connecting maps

The canonical homology comparisons give actual maps of the successor and
negative B-complexes. Their connecting square preserves identities and
two-step exact coefficient action. Coefficient transformations and sequence
maps commute in either route; all degree signs remain in the actual B
differentials. No coefficient or sequence map is assumed invertible.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC uD uE vC vD vE

namespace MixedComplex.NonsplitConnecting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem cycleComparison_comp (M : MixedComplex C) (n : ℕ) :
    ((M.underlying.sc n).mapCyclesIso (F ⋙ G)).hom =
      ((((imageObj F M).underlying).sc n).mapCyclesIso G).hom ≫
        G.map (((M.underlying.sc n).mapCyclesIso F).hom) := by
  let K := M.underlying
  let KF := (imageObj F M).underlying
  let KGF := (imageObj G (imageObj F M)).underlying
  let a := (K.sc n).mapCyclesIso F
  let b := (KF.sc n).mapCyclesIso G
  let d := (K.sc n).mapCyclesIso (F ⋙ G)
  have ha : a.hom ≫ F.map (K.iCycles n) = KF.iCycles n :=
    (K.sc n).mapCyclesIso_hom_iCycles F
  have hb : b.hom ≫ G.map (KF.iCycles n) = KGF.iCycles n :=
    (KF.sc n).mapCyclesIso_hom_iCycles G
  have hd : d.hom ≫ G.map (F.map (K.iCycles n)) = KGF.iCycles n :=
    (K.sc n).mapCyclesIso_hom_iCycles (F ⋙ G)
  apply (cancel_mono ((F ⋙ G).map (K.iCycles n))).1
  change d.hom ≫ G.map (F.map (K.iCycles n)) =
    (b.hom ≫ G.map a.hom) ≫ G.map (F.map (K.iCycles n))
  calc
    _ = KGF.iCycles n := hd
    _ = b.hom ≫ G.map (KF.iCycles n) := hb.symm
    _ = b.hom ≫ G.map (a.hom ≫ F.map (K.iCycles n)) := by rw [ha]
    _ = _ := by rw [G.map_comp, Category.assoc]

/-- The direct coefficient comparison equals the actual successive comparisons. -/
theorem homologyComparison_comp (M : MixedComplex C) (n : ℕ) :
    (homologyComparison (F ⋙ G) M n).hom =
      (homologyComparison G (imageObj F M) n).hom ≫ G.map (homologyComparison F M n).hom := by
  let K := M.underlying
  let KF := (imageObj F M).underlying
  let KGF := (imageObj G (imageObj F M)).underlying
  let a := homologyComparison F M n
  let b := homologyComparison G (imageObj F M) n
  let d := homologyComparison (F ⋙ G) M n
  let aC := (K.sc n).mapCyclesIso F
  let bC := (KF.sc n).mapCyclesIso G
  let dC := (K.sc n).mapCyclesIso (F ⋙ G)
  have ha : KF.homologyπ n ≫ a.hom = aC.hom ≫ F.map (K.homologyπ n) :=
    homologyπ_comparison F M n
  have hb : KGF.homologyπ n ≫ b.hom = bC.hom ≫ G.map (KF.homologyπ n) :=
    homologyπ_comparison G (imageObj F M) n
  have hd : KGF.homologyπ n ≫ d.hom = dC.hom ≫ G.map (F.map (K.homologyπ n)) :=
    homologyπ_comparison (F ⋙ G) M n
  apply (cancel_epi (KGF.homologyπ n)).1
  calc
    _ = dC.hom ≫ G.map (F.map (K.homologyπ n)) := hd
    _ = (bC.hom ≫ G.map aC.hom) ≫ G.map (F.map (K.homologyπ n)) := by
      rw [cycleComparison_comp F G M n]
    _ = bC.hom ≫ G.map (aC.hom ≫ F.map (K.homologyπ n)) := by
      rw [Category.assoc, G.map_comp]
    _ = bC.hom ≫ G.map (KF.homologyπ n ≫ a.hom) := by rw [ha]
    _ = (KGF.homologyπ n ≫ b.hom) ≫ G.map a.hom := by
      rw [G.map_comp, ← Category.assoc, hb]
    _ = _ := Category.assoc _ _ _

/-- The identity exact coefficient functor gives the actual identity comparison. -/
theorem homologyComparison_id (M : MixedComplex C) (n : ℕ) :
    (homologyComparison (𝟭 C) M n).hom = 𝟙 (M.underlying.homology n) := by
  have hc : ((M.underlying.sc n).mapCyclesIso (𝟭 C)).hom =
      𝟙 (M.underlying.cycles n) := by
    apply (cancel_mono (M.underlying.iCycles n)).1
    simpa only [Functor.id_map, Category.id_comp] using cycles_comparison_i (𝟭 C) M n
  apply (cancel_epi (M.underlying.homologyπ n)).1
  rw [homologyπ_comparison, hc]
  simp

/-- Forward comparison of the actual successor B-complexes. -/
def successorCoefficientComparison (M : MixedComplex C) :
    successorHomologyBComplex (imageObj F M) ⟶
      (F.mapHomologicalComplex (.up ℕ)).obj (successorHomologyBComplex M) :=
  CochainComplex.ofHom (fun n => (homologyComparison F M (n + 1)).hom)
    (fun n => (homologyB_image F M (n + 1)).symm)

/-- Forward comparison of the actual negative B-complexes, retaining the sign. -/
def negativeCoefficientComparison (M : MixedComplex C) :
    negativeHomologyBComplex (imageObj F M) ⟶
      (F.mapHomologicalComplex (.up ℕ)).obj (negativeHomologyBComplex M) :=
  CochainComplex.ofHom (fun n => (homologyComparison F M n).hom) (fun n => by
    change (homologyComparison F M n).hom ≫ F.map (-(M.homologyB n)) =
      -((imageObj F M).homologyB n) ≫ (homologyComparison F M (n + 1)).hom
    rw [F.map_neg, comp_neg, neg_comp, homologyB_image])

@[simp]
theorem successorCoefficientComparison_f (M : MixedComplex C) (n : ℕ) :
    (successorCoefficientComparison F M).f n = (homologyComparison F M (n + 1)).hom := rfl

@[simp]
theorem negativeCoefficientComparison_f (M : MixedComplex C) (n : ℕ) :
    (negativeCoefficientComparison F M).f n = (homologyComparison F M n).hom := rfl

theorem successorCoefficientComparison_id (M : MixedComplex C) :
    successorCoefficientComparison (𝟭 C) M = 𝟙 (successorHomologyBComplex M) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact homologyComparison_id M (n + 1)

theorem negativeCoefficientComparison_id (M : MixedComplex C) :
    negativeCoefficientComparison (𝟭 C) M = 𝟙 (negativeHomologyBComplex M) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact homologyComparison_id M n

/-- Exact coefficients give the whole connecting chain-map square, in every degree. -/
theorem connectingCoefficientSquare (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) :
    connectingBComplexMap (S.map (imageFunctor F)) (imageShortExact F S hS) ≫
        negativeCoefficientComparison F S.X₁ =
      successorCoefficientComparison F S.X₃ ≫
        (F.mapHomologicalComplex (.up ℕ)).map (connectingBComplexMap S hS) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact connecting_image F S hS n

/-- Actual successive negative comparisons. -/
def negativeTwoStepComparison (M : MixedComplex C) :=
  negativeCoefficientComparison G (imageObj F M) ≫
    (G.mapHomologicalComplex (.up ℕ)).map (negativeCoefficientComparison F M)

/-- Actual successive successor comparisons. -/
def successorTwoStepComparison (M : MixedComplex C) :=
  successorCoefficientComparison G (imageObj F M) ≫
    (G.mapHomologicalComplex (.up ℕ)).map (successorCoefficientComparison F M)

theorem negativeCoefficientComparison_comp (M : MixedComplex C) :
    negativeCoefficientComparison (F ⋙ G) M = negativeTwoStepComparison F G M := by
  apply HomologicalComplex.hom_ext
  intro n
  exact homologyComparison_comp F G M n

theorem successorCoefficientComparison_comp (M : MixedComplex C) :
    successorCoefficientComparison (F ⋙ G) M = successorTwoStepComparison F G M := by
  apply HomologicalComplex.hom_ext
  intro n
  exact homologyComparison_comp F G M (n + 1)

/-- The two-step exact coefficient square is the direct composite-functor square. -/
theorem twoStepConnectingCoefficientSquare (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) :
    connectingBComplexMap (S.map (imageFunctor (F ⋙ G))) (imageShortExact (F ⋙ G) S hS) ≫
        negativeTwoStepComparison F G S.X₁ =
      successorTwoStepComparison F G S.X₃ ≫
        ((F ⋙ G).mapHomologicalComplex (.up ℕ)).map (connectingBComplexMap S hS) := by
  rw [← negativeCoefficientComparison_comp, ← successorCoefficientComparison_comp]
  exact connectingCoefficientSquare (F ⋙ G) S hS

variable {F G}

/-- A coefficient transformation and a sequence map commute in both routes. -/
theorem coefficient_sequence_interchange {F' : C ⥤ D} [F'.Additive]
    (τ : F ⟶ F') {S T : ShortComplex (MixedComplex C)} (φ : S ⟶ T) :
    (imageFunctor F).mapShortComplex.map φ ≫ imageSequenceTrans τ T =
      imageSequenceTrans τ S ≫ (imageFunctor F').mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · exact (imageTrans τ).naturality φ.τ₁
  · exact (imageTrans τ).naturality φ.τ₂
  · exact (imageTrans τ).naturality φ.τ₃

/-- The induced homology maps retain the commuting coefficient/sequence routes. -/
theorem coefficient_sequence_homology_interchange {F' : C ⥤ D} [F'.Additive]
    (τ : F ⟶ F') {S T : ShortComplex (MixedComplex C)} (φ : S ⟶ T) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((imageFunctor F).mapShortComplex.map φ).τ₃).underlying n ≫
        imageTransHomology τ T.X₃ n =
      imageTransHomology τ S.X₃ n ≫
        HomologicalComplex.homologyMap (((imageFunctor F').mapShortComplex.map φ).τ₃).underlying n := by
  have h := congrArg (fun ψ : S.map (imageFunctor F) ⟶ T.map (imageFunctor F') =>
    HomologicalComplex.homologyMap ψ.τ₃.underlying n) (coefficient_sequence_interchange τ φ)
  change HomologicalComplex.homologyMap
      ((((imageFunctor F).mapShortComplex.map φ).τ₃).underlying ≫
        ((imageTrans τ).app T.X₃).underlying) n =
    HomologicalComplex.homologyMap
      (((imageTrans τ).app S.X₃).underlying ≫
        (((imageFunctor F').mapShortComplex.map φ).τ₃).underlying) n at h
  simpa only [HomologicalComplex.homologyMap_comp, imageTransHomology] using h

end MixedComplex.NonsplitConnecting
