/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeData
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Tactic

/-!
# A nonzero integer class in an injective horseshoe

The split sequence Z→Z⊞Z→Z uses the first inclusion and second projection. Actual chosen
injective endpoint resolutions and the horseshoe construction produce its middle resolution.
The coaugmentation of the integer unit is nonzero, its image in the horseshoe has a nonzero
first biproduct coordinate, and its projection to the right resolution is zero. The same
constructed data gives degreewise splittings and the exact mapped diagram for the identity
functor; no middle resolution or exactness result is supplied as an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.InjectiveHorseshoeDerivedInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ ℤ
private abbrev S : ShortComplex C := ShortComplex.mk
  (biprod.inl : N ⟶ N ⊞ N) (biprod.snd : N ⊞ N ⟶ N) (by simp)

private theorem short_exact : S.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct N N).shortExact

private def I₁ : InjectiveResolution S.X₁ := InjectiveResolution.of S.X₁
private def I₃ : InjectiveResolution S.X₃ := InjectiveResolution.of S.X₃
private abbrev H := InjectiveResolution.horseshoe (hS := short_exact) (I₁ := I₁) (I₃ := I₃)
private def coordinate : H.middle.cocomplex.X 0 ≅ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 :=
  InjectiveResolution.horseshoeMiddleXIso (hS := short_exact) (I₁ := I₁) (I₃ := I₃) 0
private def projection : H.middle.cocomplex.X 0 ⟶ I₁.cocomplex.X 0 :=
  coordinate.hom ≫ biprod.fst

private def endpointUnit : I₁.cocomplex.X 0 := (I₁.ι.f 0).hom (1 : ℤ)
private def middleUnit : H.middle.cocomplex.X 0 := (H.i.f 0).hom endpointUnit

private theorem endpoint_nonzero : endpointUnit ≠ 0 := by
  intro hzero
  let f := I₁.ι.f 0
  have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
  have hz : f.hom (1 : ℤ) = 0 := hzero
  have h : (1 : ℤ) = 0 := hf (hz.trans f.hom.map_zero.symm)
  exact (by decide : (1 : ℤ) ≠ 0) h

private theorem i_projection : H.i.f 0 ≫ projection = 𝟙 (I₁.cocomplex.X 0) := by
  have hi : H.i.f 0 ≫ coordinate.hom =
      (biprod.inl : I₁.cocomplex.X 0 ⟶ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0) :=
    InjectiveResolution.horseshoe_i_f (hS := short_exact) (I₁ := I₁) (I₃ := I₃) 0
  calc
    _ = (H.i.f 0 ≫ coordinate.hom) ≫ biprod.fst := (Category.assoc _ _ _).symm
    _ = biprod.inl ≫ (biprod.fst : I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 ⟶
        I₁.cocomplex.X 0) := congrArg (fun f => f ≫ biprod.fst) hi
    _ = 𝟙 _ := biprod.inl_fst

private theorem projection_value : projection.hom middleUnit = endpointUnit :=
  congrArg (fun f : I₁.cocomplex.X 0 ⟶ I₁.cocomplex.X 0 => f.hom endpointUnit) i_projection

example : S.ShortExact := short_exact

example : endpointUnit ≠ 0 := endpoint_nonzero

example : projection.hom middleUnit = endpointUnit := projection_value

example : middleUnit ≠ 0 := by
  intro hzero
  have hz : projection.hom middleUnit = 0 :=
    (congrArg projection.hom hzero).trans projection.hom.map_zero
  exact endpoint_nonzero (projection_value.symm.trans hz)

example : (H.p.f 0).hom middleUnit = 0 := by
  have h : H.i.f 0 ≫ H.p.f 0 = 0 := congrArg (fun f => f.f 0) H.zero
  have hv := congrArg (fun f : I₁.cocomplex.X 0 ⟶ I₃.cocomplex.X 0 => f.hom endpointUnit) h
  change (H.p.f 0).hom middleUnit = 0 at hv
  exact hv

private def D : Functor.RightDerived.HorseshoeData S short_exact :=
  Functor.RightDerived.HorseshoeData.ofEndpoints S short_exact I₁ I₃

example : D.diagram.ShortExact := D.diagram_shortExact

example (n : ℕ) : Nonempty ((D.diagram.map
    (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting) := ⟨D.split n⟩

example : (D.mapped (𝟭 C)).ShortExact := D.mapped_shortExact (𝟭 C)

end MathlibExtTest.InjectiveHorseshoeDerivedInteger
