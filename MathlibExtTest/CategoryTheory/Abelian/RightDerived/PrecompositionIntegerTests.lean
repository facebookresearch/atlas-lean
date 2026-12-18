/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.PrecompositionNormalization
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Tactic

/-!
# Integer classes under right-derived precomposition

Universe lift takes integer modules in universe zero to modules in universe one. The native
zeroth-derived map sends three to a class whose coefficient is still three after the actual
precomposition comparison. Multiplication by two gives a δ-functor morphism whose degree-zero
action sends that class to six. Its degree-zero and degree-one maps commute with the actual
connecting morphism of the split sequence Z → Z ⊞ Z → Z. The resolutions, comparison maps
and exactness of universe lift are supplied by the native module instances.

A separate coefficient isomorphism negates the lifted integer module.
Both the delta-functor and direct derived comparisons then normalize
the original class of three to the lifted integer `-3`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor.RightDerived

namespace MathlibExtTest.RightDerivedPrecompositionInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev T : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev B : D ⥤ D := 𝟭 D
private def α : T ≅ T ⋙ B := (Functor.rightUnitor T).symm
private def sourceZero : (T.rightDerived 0).obj V ≅ T.obj V :=
  (Functor.rightDerivedZeroIsoSelf T).app V
private def targetZero : (B.rightDerived 0).obj (T.obj V) ≅ T.obj V :=
  (Functor.rightDerivedZeroIsoSelf B).app (T.obj V)
private def comparison : (T.rightDerived 0).obj V ⟶ (B.rightDerived 0).obj (T.obj V) :=
  (CohomologicalDeltaFunctor.Hom.app (precompDeltaIsoOfIso T B α).hom 0).app V
private def classThree : (T.rightDerived 0).obj V :=
  (T.toRightDerivedZero.app V).hom (ULift.up (3 : ℤ) : T.obj V)

private theorem source_value : sourceZero.hom.hom classThree = ULift.up (3 : ℤ) :=
  congrArg (fun f : T.obj V ⟶ T.obj V => f.hom (ULift.up (3 : ℤ)))
    (Functor.rightDerivedZeroIsoSelf_inv_hom_id_app T V)

private theorem comparison_normalization : comparison ≫ targetZero.hom = sourceZero.hom := by
  have h : comparison ≫ targetZero.hom = sourceZero.hom ≫ α.hom.app V :=
    congrArg (fun f : T.rightDerived 0 ⟶ T ⋙ B => f.app V)
      (precompDeltaIsoOfIso_zero_normalization T B α)
  have ha : α.hom.app V = 𝟙 (T.obj V) := rfl
  exact h.trans ((congrArg (fun f : T.obj V ⟶ T.obj V => sourceZero.hom ≫ f) ha).trans
    (Category.comp_id _))

private theorem comparison_value :
    targetZero.hom.hom (comparison.hom classThree) = ULift.up (3 : ℤ) := by
  have h : T.toRightDerivedZero.app V ≫ comparison ≫ targetZero.hom = 𝟙 (T.obj V) :=
    (congrArg (fun f : (T.rightDerived 0).obj V ⟶ T.obj V =>
      T.toRightDerivedZero.app V ≫ f) comparison_normalization).trans
        (Functor.rightDerivedZeroIsoSelf_inv_hom_id_app T V)
  exact congrArg (fun f : T.obj V ⟶ T.obj V => f.hom (ULift.up (3 : ℤ))) h

example : (sourceZero.hom.hom classThree).down = (3 : ℤ) :=
  congrArg ULift.down source_value

example : (targetZero.hom.hom (comparison.hom classThree)).down = (3 : ℤ) :=
  congrArg ULift.down comparison_value

example : comparison.hom classThree ≠ 0 := by
  intro h
  have hz : targetZero.hom.hom (comparison.hom classThree) = 0 :=
    (congrArg targetZero.hom.hom h).trans targetZero.hom.hom.map_zero
  have : (3 : ℤ) = 0 := congrArg ULift.down (comparison_value.symm.trans hz)
  norm_num at this

private def twice : T ⟶ T where
  app X := (2 : ℤ) • 𝟙 (T.obj X)
  naturality {X Y} f := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

private def action (n : ℕ) : (T.rightDerived n).obj V ⟶ (T.rightDerived n).obj V :=
  (CohomologicalDeltaFunctor.Hom.app (NatTrans.rightDerivedDeltaFunctorMap twice) n).app V

private theorem action_eq (n : ℕ) : action n = (NatTrans.rightDerived twice n).app V :=
  congrArg (fun f : T.rightDerived n ⟶ T.rightDerived n => f.app V)
    (NatTrans.rightDerivedDeltaFunctorMap_app twice n)

private theorem twice_value : (twice.app V).hom (ULift.up (3 : ℤ)) =
    (ULift.up (6 : ℤ) : T.obj V) := by
  change (ULift.up ((2 : ℤ) * 3) : T.obj V) = ULift.up 6
  norm_num

private theorem action_value : sourceZero.hom.hom ((action 0).hom classThree) =
    (ULift.up (6 : ℤ) : T.obj V) := by
  let t : T.obj V ⟶ (T.rightDerived 0).obj V := T.toRightDerivedZero.app V
  have hn : t ≫ action 0 = twice.app V ≫ t :=
    (congrArg (fun f : (T.rightDerived 0).obj V ⟶ (T.rightDerived 0).obj V => t ≫ f)
      (action_eq 0)).trans (NatTrans.rightDerived_toRightDerivedZero twice V)
  have hi : t ≫ sourceZero.hom = 𝟙 (T.obj V) :=
    Functor.rightDerivedZeroIsoSelf_inv_hom_id_app T V
  have h : t ≫ action 0 ≫ sourceZero.hom = twice.app V := by
    calc
      _ = (t ≫ action 0) ≫ sourceZero.hom := (Category.assoc _ _ _).symm
      _ = (twice.app V ≫ t) ≫ sourceZero.hom := congrArg (fun f => f ≫ sourceZero.hom) hn
      _ = twice.app V ≫ (t ≫ sourceZero.hom) := Category.assoc _ _ _
      _ = twice.app V ≫ (𝟙 _) := congrArg (fun f => twice.app V ≫ f) hi
      _ = twice.app V := Category.comp_id _
  exact (congrArg (fun f : T.obj V ⟶ T.obj V => f.hom (ULift.up (3 : ℤ))) h).trans twice_value

example : (sourceZero.hom.hom ((action 0).hom classThree)).down = (6 : ℤ) :=
  congrArg ULift.down action_value

example : (action 0).hom classThree ≠ 0 := by
  intro h
  have hz : sourceZero.hom.hom ((action 0).hom classThree) = 0 :=
    (congrArg sourceZero.hom.hom h).trans sourceZero.hom.hom.map_zero
  have : (6 : ℤ) = 0 := congrArg ULift.down (action_value.symm.trans hz)
  norm_num at this

private abbrev S : ShortComplex C := ShortComplex.mk
  (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)
private theorem short_exact : S.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct V V).shortExact
private def δ : (T.rightDerived 0).obj V ⟶ (T.rightDerived 1).obj V :=
  (Functor.rightDerivedConnecting T 0).app ⟨S, short_exact⟩

example : (S.map T).ShortExact := precompShortExact T S short_exact

example : (action 1).hom (δ.hom classThree) = δ.hom ((action 0).hom classThree) := by
  have h : δ ≫ (NatTrans.rightDerived twice 1).app V =
      (NatTrans.rightDerived twice 0).app V ≫ δ :=
    canonicalConnecting_naturality_functor twice 0 ⟨S, short_exact⟩
  have h' : δ ≫ action 1 = action 0 ≫ δ := by
    rw [action_eq 1, action_eq 0]
    exact h
  exact congrArg (fun f : (T.rightDerived 0).obj V ⟶ (T.rightDerived 1).obj V =>
    f.hom classThree) h'

private def negativeCoefficientIso : T ≅ T :=
  NatIso.ofComponents
    (fun X =>
      { hom := -(𝟙 (T.obj X))
        inv := -(𝟙 (T.obj X))
        hom_inv_id := by simp
        inv_hom_id := by simp })
    (by
      intro X Y f
      change T.map f ≫ (-(𝟙 (T.obj Y))) = (-(𝟙 (T.obj X))) ≫ T.map f
      rw [Preadditive.comp_neg, Preadditive.neg_comp,
        Category.comp_id, Category.id_comp])

private def αNeg : T ≅ T ⋙ B := negativeCoefficientIso ≪≫ α

private theorem negative_coefficient_component :
    αNeg.hom.app V = -(𝟙 (T.obj V)) := by
  change -(𝟙 (T.obj V)) ≫ 𝟙 (T.obj V) = -(𝟙 (T.obj V))
  exact Category.comp_id (-(𝟙 (T.obj V)) : T.obj V ⟶ T.obj V)

private theorem negative_coefficient_value :
    (αNeg.hom.app V).hom (ULift.up (3 : ℤ)) =
      (ULift.up (-3 : ℤ) : T.obj V) := by
  rw [negative_coefficient_component]
  rfl

private def negativeComparison :
    (T.rightDerived 0).obj V ⟶ (B.rightDerived 0).obj (T.obj V) :=
  (CohomologicalDeltaFunctor.Hom.app (precompDeltaIsoOfIso T B αNeg).hom 0).app V

private theorem negative_comparison_normalization :
    negativeComparison ≫ targetZero.hom = sourceZero.hom ≫ αNeg.hom.app V :=
  congrArg (fun f : T.rightDerived 0 ⟶ T ⋙ B => f.app V)
    (precompDeltaIsoOfIso_zero_normalization T B αNeg)

private theorem negative_comparison_value :
    targetZero.hom.hom (negativeComparison.hom classThree) =
      (ULift.up (-3 : ℤ) : T.obj V) := by
  have hi : T.toRightDerivedZero.app V ≫ sourceZero.hom = 𝟙 (T.obj V) :=
    Functor.rightDerivedZeroIsoSelf_inv_hom_id_app T V
  have h : T.toRightDerivedZero.app V ≫ negativeComparison ≫ targetZero.hom =
      αNeg.hom.app V := by
    calc
      _ = T.toRightDerivedZero.app V ≫ sourceZero.hom ≫ αNeg.hom.app V :=
        congrArg (fun f : (T.rightDerived 0).obj V ⟶ T.obj V =>
          T.toRightDerivedZero.app V ≫ f) negative_comparison_normalization
      _ = (T.toRightDerivedZero.app V ≫ sourceZero.hom) ≫ αNeg.hom.app V :=
        (Category.assoc _ _ _).symm
      _ = αNeg.hom.app V := by rw [hi, Category.id_comp]
  exact (congrArg (fun f : T.obj V ⟶ T.obj V => f.hom (ULift.up (3 : ℤ))) h).trans
    negative_coefficient_value

private def directNegativeComparison :
    (T.rightDerived 0).obj V ⟶ (B.rightDerived 0).obj (T.obj V) :=
  (Functor.rightDerivedPrecompIsoOfIso T B αNeg 0).hom.app V

private theorem negative_direct_comparison_normalization :
    directNegativeComparison ≫ targetZero.hom = sourceZero.hom ≫ αNeg.hom.app V :=
  Functor.rightDerivedPrecompIsoOfIso_zeroIsoSelf T B αNeg V

private theorem negative_direct_comparison_value :
    targetZero.hom.hom (directNegativeComparison.hom classThree) =
      (ULift.up (-3 : ℤ) : T.obj V) := by
  have hi : T.toRightDerivedZero.app V ≫ sourceZero.hom = 𝟙 (T.obj V) :=
    Functor.rightDerivedZeroIsoSelf_inv_hom_id_app T V
  have h : T.toRightDerivedZero.app V ≫ directNegativeComparison ≫ targetZero.hom =
      αNeg.hom.app V := by
    calc
      _ = T.toRightDerivedZero.app V ≫ sourceZero.hom ≫ αNeg.hom.app V :=
        congrArg (fun f : (T.rightDerived 0).obj V ⟶ T.obj V =>
          T.toRightDerivedZero.app V ≫ f) negative_direct_comparison_normalization
      _ = (T.toRightDerivedZero.app V ≫ sourceZero.hom) ≫ αNeg.hom.app V :=
        (Category.assoc _ _ _).symm
      _ = αNeg.hom.app V := by rw [hi, Category.id_comp]
  exact (congrArg (fun f : T.obj V ⟶ T.obj V => f.hom (ULift.up (3 : ℤ))) h).trans
    negative_coefficient_value

/-- Natural negation is visible through both actual normalization APIs. -/
example : (targetZero.hom.hom (negativeComparison.hom classThree)).down = (-3 : ℤ) ∧
    (targetZero.hom.hom (directNegativeComparison.hom classThree)).down = (-3 : ℤ) :=
  ⟨congrArg ULift.down negative_comparison_value,
    congrArg ULift.down negative_direct_comparison_value⟩

end MathlibExtTest.RightDerivedPrecompositionInteger
