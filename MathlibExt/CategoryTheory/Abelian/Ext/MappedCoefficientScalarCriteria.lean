/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientKernelCokernelFunctors
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyScalarPresentation

/-!
# Actual scalar-change criteria for original coefficient homology maps

The earned scalar homology charts commute with every original complex map.
Their native injective and surjective components reflect zero maps,
injectivity and surjectivity on the original homology carriers. The ring
homomorphism is arbitrary; no flatness or target homology-map property is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B] {X Y : C} (r : Retract X Y)
  (χ : A →+* B) {S T : ShortComplex (CoefficientObstructionDiagram C B)} (b : S ⟶ T) (m : ℕ)

private theorem scalarHomologyMap_square_apply
    (x : (coefficientHomologyFunctor r m).obj (S.map (restrictFunctor χ))) :
    (scalarCoefficientHomologyPresentationIso r χ T m).hom.hom
        (((coefficientHomologyFunctor r m).map ((restrictFunctor χ).mapShortComplex.map b)).hom x) =
      ((coefficientHomologyFunctor r m).map b).hom
        ((scalarCoefficientHomologyPresentationIso r χ S m).hom.hom x) :=
  congrArg (fun f : (coefficientHomologyFunctor r m).obj (S.map (restrictFunctor χ)) ⟶
    (ModuleCat.restrictScalars χ).obj ((coefficientHomologyFunctor r m).obj T) => f.hom x)
    (scalarCoefficientHomologyPresentationIso_naturality r χ S m b)

/-- **Arbitrary original scalar restriction reflects and preserves zero homology maps.**
For original `χ,b,r,m`, \(H(Res_\chi b)=0\iff H(b)=0\), by the earned source
and target scalar homology charts. No coefficient-ring or flatness restriction is needed.

Source: actual original scalar homology naturality and native chart surjectivity/injectivity.
-/
theorem coefficientHomologyMap_scalar_zero_iff :
    (coefficientHomologyFunctor r m).map ((restrictFunctor χ).mapShortComplex.map b) = 0 ↔
      (coefficientHomologyFunctor r m).map b = 0 := by
  have hs : Function.Surjective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have ht : Function.Injective (scalarCoefficientHomologyPresentationIso r χ T m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x', hx'⟩ := hs x
    have hn := scalarHomologyMap_square_apply r χ b m x'
    rw [h, map_zero, hx'] at hn
    exact hn.symm
  · intro h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ht
    simp only [scalarHomologyMap_square_apply, h, map_zero]

/-- **Arbitrary original scalar restriction reflects and preserves injectivity of homology maps.**
For original `χ,b,r,m`, the actual scalar-restricted homology map is injective
iff the original `B`-module homology map is injective, using the native two charts.

Source: original scalar map square and earned native scalar homology chart inverses.
-/
theorem coefficientHomologyMap_scalar_injective_iff :
    Function.Injective
        ((coefficientHomologyFunctor r m).map ((restrictFunctor χ).mapShortComplex.map b)).hom ↔
      Function.Injective ((coefficientHomologyFunctor r m).map b).hom := by
  have hs : Function.Surjective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hiS : Function.Injective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hiT : Function.Injective (scalarCoefficientHomologyPresentationIso r χ T m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hi x y hxy
    obtain ⟨x', hx'⟩ := hs x
    obtain ⟨y', hy'⟩ := hs y
    have he : ((coefficientHomologyFunctor r m).map
        ((restrictFunctor χ).mapShortComplex.map b)).hom x' =
      ((coefficientHomologyFunctor r m).map
        ((restrictFunctor χ).mapShortComplex.map b)).hom y' := by
      apply hiT
      rw [scalarHomologyMap_square_apply, scalarHomologyMap_square_apply, hx', hy', hxy]
    exact hx'.symm.trans ((congrArg
      (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom (hi he)).trans hy')
  · intro hi x y hxy
    apply hiS
    apply hi
    have hn := congrArg (scalarCoefficientHomologyPresentationIso r χ T m).hom.hom hxy
    rwa [scalarHomologyMap_square_apply, scalarHomologyMap_square_apply] at hn

/-- **Arbitrary original scalar restriction reflects and preserves surjectivity of homology maps.**
For original `χ,b,r,m`, an actual scalar-restricted homology map is surjective
iff the original homology map is surjective. Original scalar charts supply the needed lifts.

Source: actual scalar map square and native source/target homology chart surjectivity.
-/
theorem coefficientHomologyMap_scalar_surjective_iff :
    Function.Surjective
        ((coefficientHomologyFunctor r m).map ((restrictFunctor χ).mapShortComplex.map b)).hom ↔
      Function.Surjective ((coefficientHomologyFunctor r m).map b).hom := by
  have hs : Function.Surjective (scalarCoefficientHomologyPresentationIso r χ S m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have ht : Function.Surjective (scalarCoefficientHomologyPresentationIso r χ T m).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hiT : Function.Injective (scalarCoefficientHomologyPresentationIso r χ T m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hf y
    obtain ⟨y', hy'⟩ := ht y
    obtain ⟨x', hx'⟩ := hf y'
    refine ⟨(scalarCoefficientHomologyPresentationIso r χ S m).hom.hom x', ?_⟩
    have hn := scalarHomologyMap_square_apply r χ b m x'
    rw [hx', hy'] at hn
    exact hn.symm
  · intro hf y
    obtain ⟨x', hx'⟩ := hf ((scalarCoefficientHomologyPresentationIso r χ T m).hom.hom y)
    obtain ⟨x, hx⟩ := hs x'
    refine ⟨x, ?_⟩
    apply hiT
    rw [scalarHomologyMap_square_apply, hx, hx']

/-- **Actual scalar change retains the original homology-map bijectivity criterion.**
For original `χ,b,r,m`, native bijectivity is equivalent before and after
the actual scalar-restricted coefficient complex, without an assumed map isomorphism.

Source: the earned original scalar injectivity and surjectivity equivalences.
-/
theorem coefficientHomologyMap_scalar_bijective_iff :
    Function.Bijective
        ((coefficientHomologyFunctor r m).map ((restrictFunctor χ).mapShortComplex.map b)).hom ↔
      Function.Bijective ((coefficientHomologyFunctor r m).map b).hom :=
  and_congr (coefficientHomologyMap_scalar_injective_iff r χ b m)
    (coefficientHomologyMap_scalar_surjective_iff r χ b m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
