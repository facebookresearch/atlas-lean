/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyCycleCriteria
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyScalarPresentation
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientDiagramComposition

/-!
# Actual scalar coherence of raw exact homology comparisons

The earned scalar homology chart retains each original cycle class. Exact cycle
transport is unchanged on original vectors by scalar restriction, so the actual
raw exact homology map commutes with the source and target scalar charts. Native
chart inverses give scalar invariance of zero and injectivity without a flatness
or target comparison hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA uB

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y) (χ : A →+* B)
  (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ)

/-- **The earned scalar homology chart retains every original cycle class.**
For original `χ,S,r,m` and `z∈Z_A^m(Resχ S)`, the actual scalar chart sends `[z]`
to the class of the same original vector in the restricted native `B`-module homology.

Source: actual scalar presentation coordinate and original cycle-class quotient coordinates.
-/
theorem scalarCoefficientHomologyPresentationIso_class
    (z : coefficientCycles r (S.map (restrictFunctor χ)) m) :
    (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom
        ((coefficientCycleClass r (S.map (restrictFunctor χ)) m).hom z) =
      (coefficientCycleClass r S m).hom z := by
  apply (ModuleCat.mono_iff_injective (coefficientHomologyPresentationIso r S m).hom).mp
    inferInstance
  have hn := congrArg (fun f :
      (coefficientHomologyFunctor r m).obj (S.map (restrictFunctor χ)) ⟶
        (ModuleCat.restrictScalars χ).obj (coefficientPresentationModule r S m) =>
      f.hom ((coefficientCycleClass r (S.map (restrictFunctor χ)) m).hom z))
    (scalarCoefficientHomologyPresentationIso_coordinate r χ S m)
  change (coefficientHomologyPresentationIso r S m).hom.hom
      ((scalarCoefficientHomologyPresentationIso r χ S m).hom.hom
        ((coefficientCycleClass r (S.map (restrictFunctor χ)) m).hom z)) =
    (scalarCoefficientPresentationIso r χ S m).hom.hom
      ((coefficientHomologyPresentationIso r (S.map (restrictFunctor χ)) m).hom.hom
        ((coefficientCycleClass r (S.map (restrictFunctor χ)) m).hom z)) at hn
  rw [coefficientCycleClass_coordinate, scalarCoefficientPresentationIso_mk] at hn
  rw [coefficientCycleClass_coordinate]
  exact hn

/-- **The actual raw exact homology comparison commutes with original scalar restriction.**
For original `F,χ,S,r,m` and a scalar-restricted source homology vector `h`, the
target scalar chart of `F_H(h)` is `F_H` of its original source scalar chart.
No scalar-preservation outcome is an input to either actual homology map.

Source: actual source/target scalar class charts and earned raw exact cycle-class formula.
-/
theorem exactCoefficientHomologyLinearMap_scalar
    (h : (coefficientHomologyFunctor r m).obj (S.map (restrictFunctor χ))) :
    (scalarCoefficientHomologyPresentationIso (r.map F) χ
        (S.map (exactCoefficientFunctor F)) m).hom.hom
      (exactCoefficientHomologyLinearMap F r (S.map (restrictFunctor χ)) m h) =
    exactCoefficientHomologyLinearMap F r S m
      ((scalarCoefficientHomologyPresentationIso r χ S m).hom.hom h) := by
  obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective r (S.map (restrictFunctor χ)) m h
  rw [exactCoefficientHomologyLinearMap_class, scalarCoefficientHomologyPresentationIso_class,
    scalarCoefficientHomologyPresentationIso_class, exactCoefficientHomologyLinearMap_class]
  apply congrArg (coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom
  apply Subtype.ext
  rfl

/-- **Arbitrary original scalar restriction reflects and preserves zero of raw exact
homology maps.**
For original `F,χ,S,r,m`, the actual `A`-linear exact homology map after restriction
is zero iff the original `B`-linear exact homology map is zero.

Source: earned scalar exact-homology square and native scalar chart surjectivity/injectivity.
-/
theorem exactCoefficientHomologyLinearMap_scalar_zero_iff :
    exactCoefficientHomologyLinearMap F r (S.map (restrictFunctor χ)) m = 0 ↔
      exactCoefficientHomologyLinearMap F r S m = 0 := by
  have hs : Function.Surjective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have ht : Function.Injective (scalarCoefficientHomologyPresentationIso (r.map F) χ
      (S.map (exactCoefficientFunctor F)) m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨x', hx'⟩ := hs x
    have hn := exactCoefficientHomologyLinearMap_scalar F r χ S m x'
    rw [h, map_zero, hx'] at hn
    exact hn.symm
  · intro h
    apply LinearMap.ext
    intro x
    apply ht
    simp only [exactCoefficientHomologyLinearMap_scalar, h, map_zero]

/-- **Arbitrary scalar restriction retains injectivity of the actual raw exact homology
comparison.**
For original `F,χ,S,r,m`, exact homology-map injectivity is equivalent before and
after scalar restriction, by the actual source/target scalar homology charts.

Source: earned scalar exact-homology naturality and native chart inverse functions.
-/
theorem exactCoefficientHomologyLinearMap_scalar_injective_iff :
    Function.Injective (exactCoefficientHomologyLinearMap F r (S.map (restrictFunctor χ)) m) ↔
      Function.Injective (exactCoefficientHomologyLinearMap F r S m) := by
  have hs : Function.Surjective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hiS : Function.Injective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hiT : Function.Injective (scalarCoefficientHomologyPresentationIso (r.map F) χ
      (S.map (exactCoefficientFunctor F)) m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hi x y hxy
    obtain ⟨x', hx'⟩ := hs x
    obtain ⟨y', hy'⟩ := hs y
    have he : exactCoefficientHomologyLinearMap F r (S.map (restrictFunctor χ)) m x' =
        exactCoefficientHomologyLinearMap F r (S.map (restrictFunctor χ)) m y' := by
      apply hiT
      rw [exactCoefficientHomologyLinearMap_scalar, exactCoefficientHomologyLinearMap_scalar,
        hx', hy', hxy]
    exact hx'.symm.trans ((congrArg (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom
      (hi he)).trans hy')
  · intro hi x y hxy
    apply hiS
    apply hi
    have hn := congrArg (scalarCoefficientHomologyPresentationIso (r.map F) χ
      (S.map (exactCoefficientFunctor F)) m).hom.hom hxy
    rwa [exactCoefficientHomologyLinearMap_scalar, exactCoefficientHomologyLinearMap_scalar] at hn

/-- **Arbitrary scalar restriction retains surjectivity of the actual raw exact
homology comparison.**
For original `F,χ,S,r,m`, the original source and target scalar chart lifts give
equivalent actual raw exact homology surjectivity, without a flatness premise.

Source: earned scalar comparison square and native chart surjectivity/injectivity.
-/
theorem exactCoefficientHomologyLinearMap_scalar_surjective_iff :
    Function.Surjective (exactCoefficientHomologyLinearMap F r (S.map (restrictFunctor χ)) m) ↔
      Function.Surjective (exactCoefficientHomologyLinearMap F r S m) := by
  have hs : Function.Surjective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have ht : Function.Surjective (scalarCoefficientHomologyPresentationIso (r.map F) χ
      (S.map (exactCoefficientFunctor F)) m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hiT : Function.Injective (scalarCoefficientHomologyPresentationIso (r.map F) χ
      (S.map (exactCoefficientFunctor F)) m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hf y
    obtain ⟨y', hy'⟩ := ht y
    obtain ⟨x', hx'⟩ := hf y'
    refine ⟨(scalarCoefficientHomologyPresentationIso r χ S m).hom.hom x', ?_⟩
    have hn := exactCoefficientHomologyLinearMap_scalar F r χ S m x'
    rw [hx', hy'] at hn
    exact hn.symm
  · intro hf y
    obtain ⟨x', hx'⟩ := hf ((scalarCoefficientHomologyPresentationIso (r.map F) χ
      (S.map (exactCoefficientFunctor F)) m).hom.hom y)
    obtain ⟨x, hx⟩ := hs x'
    refine ⟨x, ?_⟩
    apply hiT
    rw [exactCoefficientHomologyLinearMap_scalar, hx, hx']

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
