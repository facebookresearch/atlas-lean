/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.FromNonnegativeCochains
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Native nonnegative δ-functor endpoints

The identity families of natural-number-indexed integer chain and cochain complexes
give δ-functors in their original degrees. A split sequence of singleton complexes
tests the degree-zero epi and mono maps. The singleton class represented by `7`
is nonzero, and multiplication by `2` carries it to the class represented by `14`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace FromComplexEndpointTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev Ah := ChainComplex C ℕ
private abbrev Ac := CochainComplex C ℕ

private theorem identityExact {D : Type*} [Category* D] [HasZeroMorphisms D]
    (S : ShortComplex.ShortExactSequences D) : (S.obj.map (𝟭 D)).ShortExact := by
  change S.obj.ShortExact
  exact S.property

private def homological : HomologicalDeltaFunctor Ah C :=
  HomologicalDeltaFunctor.ofNonnegativeChains Ah C (𝟭 Ah) identityExact

private def cohomological : CohomologicalDeltaFunctor Ac C :=
  CohomologicalDeltaFunctor.ofNonnegativeCochainsDirect Ac C (𝟭 Ac) identityExact

private abbrev Xh := (ChainComplex.single₀ C).obj Z
private abbrev Xc := (CochainComplex.single₀ C).obj Z

private def homologicalZeroIso : (homological.T 0).obj Xh ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) (0 : ℕ) Z

private def cohomologicalZeroIso : (cohomological.T 0).obj Xc ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) (0 : ℕ) Z

private def hClass : (homological.T 0).obj Xh :=
  homologicalZeroIso.inv.hom (7 : ℤ)

private def cClass : (cohomological.T 0).obj Xc :=
  cohomologicalZeroIso.inv.hom (7 : ℤ)

example (K : Ah) (n : ℕ) : (homological.T n).obj K = K.homology n := rfl

example (K : Ac) (n : ℕ) : (cohomological.T n).obj K = K.homology n := rfl

example (n : ℕ) (S : ShortComplex.ShortExactSequences Ah) :
    (homological.connecting n).app S = (identityExact S).δ (n + 1) n (by rfl) :=
  HomologicalDeltaFunctor.ofNonnegativeChains_connecting_app Ah C (𝟭 Ah) identityExact n S

example (n : ℕ) (S : ShortComplex.ShortExactSequences Ac) :
    (cohomological.connecting n).app S = (identityExact S).δ n (n + 1) (by rfl) :=
  CohomologicalDeltaFunctor.ofNonnegativeCochainsDirect_connecting_app
    Ac C (𝟭 Ac) identityExact n S

private def splitSequence {D : Type*} [Category* D] [Abelian D] (K : D) :
    ShortComplex D :=
  ShortComplex.mk (biprod.inl : K ⟶ K ⊞ K) biprod.snd biprod.inl_snd

private theorem splitSequence_shortExact {D : Type*} [Category* D] [Abelian D] (K : D) :
    (splitSequence K).ShortExact := by
  let s : (splitSequence K).Splitting :=
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  exact s.shortExact

private def Sh : ShortComplex.ShortExactSequences Ah :=
  ⟨splitSequence Xh, splitSequence_shortExact Xh⟩

private def Sc : ShortComplex.ShortExactSequences Ac :=
  ⟨splitSequence Xc, splitSequence_shortExact Xc⟩

example : Epi ((homological.T 0).map Sh.obj.g) := homological.epiZero Sh

example : Mono ((cohomological.T 0).map Sc.obj.f) := cohomological.monoZero Sc

example :
    (homological.T 0).map (biprod.inr : Xh ⟶ Xh ⊞ Xh) ≫
      (homological.T 0).map Sh.obj.g = 𝟙 ((homological.T 0).obj Xh) := by
  change (homological.T 0).map (biprod.inr : Xh ⟶ Xh ⊞ Xh) ≫
    (homological.T 0).map (biprod.snd : Xh ⊞ Xh ⟶ Xh) = _
  rw [← CategoryTheory.Functor.map_comp, biprod.inr_snd]
  exact (homological.T 0).map_id Xh

example :
    (cohomological.T 0).map Sc.obj.f ≫
      (cohomological.T 0).map (biprod.fst : Xc ⊞ Xc ⟶ Xc) =
        𝟙 ((cohomological.T 0).obj Xc) := by
  change (cohomological.T 0).map (biprod.inl : Xc ⟶ Xc ⊞ Xc) ≫
    (cohomological.T 0).map (biprod.fst : Xc ⊞ Xc ⟶ Xc) = _
  rw [← CategoryTheory.Functor.map_comp, biprod.inl_fst]
  exact (cohomological.T 0).map_id Xc

example : homologicalZeroIso.hom.hom hClass = (7 : ℤ) :=
  ModuleCat.hom_inv_apply homologicalZeroIso (7 : ℤ)

example : cohomologicalZeroIso.hom.hom cClass = (7 : ℤ) :=
  ModuleCat.hom_inv_apply cohomologicalZeroIso (7 : ℤ)

example : hClass ≠ 0 := by
  intro h
  have hValue := congrArg homologicalZeroIso.hom.hom h
  rw [map_zero] at hValue
  have hSeven := ModuleCat.hom_inv_apply homologicalZeroIso (7 : ℤ)
  change homologicalZeroIso.hom.hom hClass = (7 : ℤ) at hSeven
  rw [hSeven] at hValue
  exact (by decide : (7 : ℤ) ≠ 0) hValue

example : cClass ≠ 0 := by
  intro h
  have hValue := congrArg cohomologicalZeroIso.hom.hom h
  rw [map_zero] at hValue
  have hSeven := ModuleCat.hom_inv_apply cohomologicalZeroIso (7 : ℤ)
  change cohomologicalZeroIso.hom.hom cClass = (7 : ℤ) at hSeven
  rw [hSeven] at hValue
  exact (by decide : (7 : ℤ) ≠ 0) hValue

private theorem homologicalScalarSquare :
    (homological.T 0).map ((ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)) ≫
      homologicalZeroIso.hom = homologicalZeroIso.hom ≫ ((2 : ℤ) • 𝟙 Z) :=
  HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    (ComplexShape.down ℕ) (0 : ℕ) ((2 : ℤ) • 𝟙 Z)

private theorem cohomologicalScalarSquare :
    (cohomological.T 0).map ((CochainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)) ≫
      cohomologicalZeroIso.hom = cohomologicalZeroIso.hom ≫ ((2 : ℤ) • 𝟙 Z) :=
  HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    (ComplexShape.up ℕ) (0 : ℕ) ((2 : ℤ) • 𝟙 Z)

example :
    (homological.T 0).map ((ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)) ≫
      homologicalZeroIso.hom = homologicalZeroIso.hom ≫ ((2 : ℤ) • 𝟙 Z) :=
  homologicalScalarSquare

example :
    (cohomological.T 0).map ((CochainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)) ≫
      cohomologicalZeroIso.hom = cohomologicalZeroIso.hom ≫ ((2 : ℤ) • 𝟙 Z) :=
  cohomologicalScalarSquare

example :
    homologicalZeroIso.hom.hom
      (((homological.T 0).map ((ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z))).hom hClass) =
        (14 : ℤ) := by
  have h := ConcreteCategory.congr_hom homologicalScalarSquare hClass
  simp only [ConcreteCategory.comp_apply] at h
  change homologicalZeroIso.hom.hom
    (((homological.T 0).map ((ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z))).hom hClass) =
      ((2 : ℤ) • 𝟙 Z).hom (homologicalZeroIso.hom.hom hClass) at h
  have hSeven : homologicalZeroIso.hom.hom hClass = (7 : ℤ) :=
    ModuleCat.hom_inv_apply homologicalZeroIso (7 : ℤ)
  exact h.trans (by rw [hSeven]; rfl)

example :
    cohomologicalZeroIso.hom.hom
      (((cohomological.T 0).map ((CochainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z))).hom cClass) =
        (14 : ℤ) := by
  have h := ConcreteCategory.congr_hom cohomologicalScalarSquare cClass
  simp only [ConcreteCategory.comp_apply] at h
  change cohomologicalZeroIso.hom.hom
    (((cohomological.T 0).map ((CochainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z))).hom cClass) =
      ((2 : ℤ) • 𝟙 Z).hom (cohomologicalZeroIso.hom.hom cClass) at h
  have hSeven : cohomologicalZeroIso.hom.hom cClass = (7 : ℤ) :=
    ModuleCat.hom_inv_apply cohomologicalZeroIso (7 : ℤ)
  exact h.trans (by rw [hSeven]; rfl)

end FromComplexEndpointTests
