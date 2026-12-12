/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinExact
public import MathlibExt.Algebra.Homology.MixedComplex.ConnectingCoefficientComposition
public import Mathlib.Algebra.Polynomial.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Bivariant coefficient routes on a nonsplit Bockstein sequence

Multiplication by two on the coefficient sequence and multiplication by
negative one on the coefficient functor give the same actual route. Their
integral component has value (-2,-4), and the modulo-three component has
value (1,2). The same nonsplit sequence exercises identity comparisons and
two-step flat polynomial coefficients in every degree.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open MixedComplex.NonsplitConnecting MixedComplex.BocksteinModel
open scoped ModuleCat.ChangeOfRings

namespace MathlibExtTest.NonsplitBocksteinCoefficientRoutes

private abbrev S := bocksteinSequence
private abbrev hS := bocksteinSequence_shortExact
private abbrev I := 𝟭 (ModuleCat ℤ)

private def coefficientScale (a : ℤ) : coefficientThree ⟶ coefficientThree where
  τ₁ := a • 𝟙 integers
  τ₂ := a • 𝟙 integers
  τ₃ := a • 𝟙 modThree
  comm₁₂ := by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  comm₂₃ := by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]

private def sequenceScale (a : ℤ) : S ⟶ S :=
  coefficientFunctor.mapShortComplex.map (coefficientScale a)

private def coefficientTransformation (a : ℤ) : I ⟶ I := a • 𝟙 I

private def sequenceThenCoefficient (a b : ℤ) :
    S.map (imageFunctor I) ⟶ S.map (imageFunctor I) :=
  (imageFunctor I).mapShortComplex.map (sequenceScale a) ≫
    imageSequenceTrans (coefficientTransformation b) S

private def coefficientThenSequence (a b : ℤ) :
    S.map (imageFunctor I) ⟶ S.map (imageFunctor I) :=
  imageSequenceTrans (coefficientTransformation b) S ≫
    (imageFunctor I).mapShortComplex.map (sequenceScale a)

example (a b : ℤ) : sequenceThenCoefficient a b = coefficientThenSequence a b :=
  coefficient_sequence_interchange (coefficientTransformation b) (sequenceScale a)

example : ((sequenceThenCoefficient 2 (-1)).τ₂.underlying.f 1).hom
    ((1 : ℤ), (2 : ℤ)) = (-2, -4) := by
  change (-1 : ℤ) • ((2 : ℤ) • ((1 : ℤ), (2 : ℤ))) = (-2, -4)
  norm_num

example : ((coefficientThenSequence 2 (-1)).τ₂.underlying.f 1).hom
    ((1 : ℤ), (2 : ℤ)) = (-2, -4) := by
  rw [← show sequenceThenCoefficient 2 (-1) = coefficientThenSequence 2 (-1) from
    coefficient_sequence_interchange (coefficientTransformation (-1)) (sequenceScale 2)]
  change (-1 : ℤ) • ((2 : ℤ) • ((1 : ℤ), (2 : ℤ))) = (-2, -4)
  norm_num

example : ((sequenceThenCoefficient 2 (-1)).τ₃.underlying.f 1).hom
    ((1 : ZMod 3), (2 : ZMod 3)) = (1, 2) := by
  change (-1 : ℤ) • ((2 : ℤ) • ((1 : ZMod 3), (2 : ZMod 3))) = (1, 2)
  norm_num

example (n : ℕ) :
    HomologicalComplex.homologyMap
        (((imageFunctor I).mapShortComplex.map (sequenceScale 2)).τ₃).underlying n ≫
        imageTransHomology (coefficientTransformation (-1)) S.X₃ n =
      imageTransHomology (coefficientTransformation (-1)) S.X₃ n ≫
        HomologicalComplex.homologyMap
          (((imageFunctor I).mapShortComplex.map (sequenceScale 2)).τ₃).underlying n :=
  coefficient_sequence_homology_interchange (coefficientTransformation (-1)) (sequenceScale 2) n

example : successorCoefficientComparison I S.X₃ = 𝟙 (successorHomologyBComplex S.X₃) :=
  successorCoefficientComparison_id S.X₃

example : negativeCoefficientComparison I S.X₁ = 𝟙 (negativeHomologyBComplex S.X₁) :=
  negativeCoefficientComparison_id S.X₁

private abbrev P := Polynomial ℤ
private abbrev f : ℤ →+* P := algebraMap ℤ P
private abbrev F := ModuleCat.extendScalars f
private abbrev restrictedP := (ModuleCat.restrictScalars f).obj (ModuleCat.of P P)

private def restrictedPEquiv : restrictedP ≃ₗ[ℤ] P where
  toFun p := p
  invFun p := p
  left_inv p := rfl
  right_inv p := rfl
  map_add' p q := rfl
  map_smul' r p := by change algebraMap ℤ P r * p = r • p; simp [Algebra.smul_def]

private instance : Module.Flat ℤ restrictedP := Module.Flat.of_linearEquiv restrictedPEquiv

example : negativeCoefficientComparison (I ⋙ F) S.X₁ = negativeTwoStepComparison I F S.X₁ :=
  negativeCoefficientComparison_comp I F S.X₁

example : successorCoefficientComparison (I ⋙ F) S.X₃ = successorTwoStepComparison I F S.X₃ :=
  successorCoefficientComparison_comp I F S.X₃

example :
    connectingBComplexMap (S.map (imageFunctor (I ⋙ F))) (imageShortExact (I ⋙ F) S hS) ≫
        negativeTwoStepComparison I F S.X₁ =
      successorTwoStepComparison I F S.X₃ ≫
        ((I ⋙ F).mapHomologicalComplex (.up ℕ)).map (connectingBComplexMap S hS) :=
  twoStepConnectingCoefficientSquare I F S hS

example (n : ℕ) :
    connecting (S.map (imageFunctor (I ⋙ F))) (imageShortExact (I ⋙ F) S hS) n ≫
        (imageObj (I ⋙ F) S.X₁).homologyB n +
      (imageObj (I ⋙ F) S.X₃).homologyB (n + 1) ≫
        connecting (S.map (imageFunctor (I ⋙ F))) (imageShortExact (I ⋙ F) S hS) (n + 1) = 0 :=
  connecting_homologyB_add _ _ n

end MathlibExtTest.NonsplitBocksteinCoefficientRoutes
