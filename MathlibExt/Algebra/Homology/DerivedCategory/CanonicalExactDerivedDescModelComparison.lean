/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactDerivedDescModel
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedCoefficientModel

/-!
# Canonical unbounded pullback on actual supplied K-injective models

The same source and target model units and actual augmentation homotopy
identify the raw model map with canonical derived pullback. The comparison
uses the existing universal units and exact-functor factors. Its cohomology
reader square holds in every integer degree with independent category worlds.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC uD vD uE vE wC wD wE wGC wGD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [IsGrothendieckAbelian.{wGC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [IsGrothendieckAbelian.{wGD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wE} E]
  (F : C ⥤ E) [F.Additive] (G : C ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] (H : D ⥤ E) [H.Additive]
  (τ : F ⟶ G ⋙ H)

local notation "Ab" => E
local notation "ShX" => D
local notation "ShY" => C
local notation "ΓX" => H
local notation "ΓY" => F
local notation "P" => G
local notation "Pc" => G.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Ph" => G.mapHomotopyCategory (ComplexShape.up ℤ)
local notation "qX" => HomotopyCategory.quotient D (ComplexShape.up ℤ)
local notation "qY" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "LX" => (DerivedCategory.Qh :
  HomotopyCategory D (ComplexShape.up ℤ) ⥤ DerivedCategory D)
local notation "LY" => (DerivedCategory.Qh :
  HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C)
local notation "LAb" => (DerivedCategory.Qh :
  HomotopyCategory E (ComplexShape.up ℤ) ⥤ DerivedCategory E)
local notation "FX" => H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ LAb
local notation "FY" => F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ LAb
local notation "RX" => HomotopyCategory.KInjectiveResolution.totalRightDerived D FX
local notation "RY" => HomotopyCategory.KInjectiveResolution.totalRightDerived C FY
local notation "ηX" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit D FX
local notation "ηY" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C FY
local notation "α" => τ
local notation "ρ" => exactDerivedDesc F G H RX ηX RY ηY τ

/-- The literal exact-functor model map agrees with canonical restriction
through the comparisons constructed from the same supplied model units. -/
theorem canonicalExactDerivedDesc_model_square
    {K I : CochainComplex ShY ℤ} {J : CochainComplex ShX ℤ}
    (ιY : K ⟶ I) (ιX : Pc.obj K ⟶ J) (t : Pc.obj I ⟶ J)
    [QuasiIso ιY] [QuasiIso ιX] [I.IsKInjective] [J.IsKInjective]
    (h : Homotopy (Pc.map ιY ≫ t) ιX) :
    let eY := Functor.rightDerivedKInjectiveModelIso FY LY RY ηY ιY
    let eX := Functor.rightDerivedKInjectiveModelIso FX LX RX ηX ιX
    let th := (P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I ≫ qX.map t
    let aK := P.mapDerivedCategoryFactorsh.hom.app (qY.obj K) ≫
      LX.map ((P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K)
    let raw := LAb.map
      ((α.mapHomotopyCategory (ComplexShape.up ℤ) ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ ΓX))
          (ComplexShape.up ℤ)).inv).app (qY.obj I)) ≫ FX.map th
    eY.hom ≫ ρ.app (LY.obj (qY.obj K)) ≫ RX.map aK = raw ≫ eX.hom := by
  letI := HomotopyCategory.KInjectiveResolution.totalRightDerived_isRightDerivedFunctor ShY FY
  letI := HomotopyCategory.KInjectiveResolution.totalRightDerived_isRightDerivedFunctor ShX FX
  let eY := Functor.rightDerivedKInjectiveModelIso FY LY RY ηY ιY
  let eX := Functor.rightDerivedKInjectiveModelIso FX LX RX ηX ιX
  let EH := P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)
  let th := EH.hom.app I ≫ qX.map t
  let aK := P.mapDerivedCategoryFactorsh.hom.app (qY.obj K) ≫ LX.map (EH.hom.app K)
  let sY := LY.map (qY.map ιY)
  let vX := LX.map (qX.map ιX)
  let rI := P.mapDerivedCategoryFactorsh.hom.app (qY.obj I) ≫ LX.map th
  let raw := LAb.map
    ((α.mapHomotopyCategory (ComplexShape.up ℤ) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ ΓX))
        (ComplexShape.up ℤ)).inv).app (qY.obj I)) ≫ FX.map th
  have hh : qX.map (Pc.map ιY) ≫ qX.map t = qX.map ιX :=
    (qX.map_comp (Pc.map ιY) t).symm.trans (HomotopyCategory.eq_of_homotopy _ _ h)
  have hth : Ph.map (qY.map ιY) ≫ th = EH.hom.app K ≫ qX.map ιX := by
    calc
      Ph.map (qY.map ιY) ≫ (EH.hom.app I ≫ qX.map t) =
          (Ph.map (qY.map ιY) ≫ EH.hom.app I) ≫ qX.map t :=
        (Category.assoc _ _ _).symm
      _ = (EH.hom.app K ≫ qX.map (Pc.map ιY)) ≫ qX.map t :=
        congrArg (fun a ↦ a ≫ qX.map t) (EH.hom.naturality ιY)
      _ = EH.hom.app K ≫ qX.map ιX :=
        (Category.assoc _ _ _).trans (congrArg (fun a ↦ EH.hom.app K ≫ a) hh)
  have hr : P.mapDerivedCategory.map sY ≫ rI = aK ≫ vX := by
    calc
      P.mapDerivedCategory.map sY ≫
          (P.mapDerivedCategoryFactorsh.hom.app (qY.obj I) ≫ LX.map th) =
          (P.mapDerivedCategory.map sY ≫
            P.mapDerivedCategoryFactorsh.hom.app (qY.obj I)) ≫ LX.map th :=
        (Category.assoc _ _ _).symm
      _ = (P.mapDerivedCategoryFactorsh.hom.app (qY.obj K) ≫
          LX.map (Ph.map (qY.map ιY))) ≫ LX.map th :=
        congrArg (fun a ↦ a ≫ LX.map th)
          (P.mapDerivedCategoryFactorsh.hom.naturality (qY.map ιY))
      _ = P.mapDerivedCategoryFactorsh.hom.app (qY.obj K) ≫
          LX.map (EH.hom.app K ≫ qX.map ιX) := by
        rw [Category.assoc, ← LX.map_comp, hth]
      _ = aK ≫ vX := by
        rw [LX.map_comp]
        exact (Category.assoc _ _ _).symm
  have hm : eY.hom ≫ ρ.app (LY.obj (qY.obj K)) ≫ RX.map (aK ≫ vX) =
      raw ≫ ηX.app (qX.obj J) := by
    calc
      eY.hom ≫ ρ.app (LY.obj (qY.obj K)) ≫ RX.map (aK ≫ vX) =
          eY.hom ≫ ρ.app (LY.obj (qY.obj K)) ≫
            RX.map (P.mapDerivedCategory.map sY ≫ rI) :=
        congrArg (fun a ↦ eY.hom ≫ ρ.app (LY.obj (qY.obj K)) ≫ RX.map a) hr.symm
      _ = eY.hom ≫
          (ρ.app (LY.obj (qY.obj K)) ≫ RX.map (P.mapDerivedCategory.map sY)) ≫
            RX.map rI := by
        rw [RX.map_comp]
        simp only [Category.assoc]
      _ = eY.hom ≫ (RY.map sY ≫ ρ.app (LY.obj (qY.obj I))) ≫ RX.map rI :=
        congrArg (fun a ↦ eY.hom ≫ a ≫ RX.map rI) (ρ.naturality sY).symm
      _ = (eY.hom ≫ RY.map sY) ≫
          (ρ.app (LY.obj (qY.obj I)) ≫ RX.map rI) :=
        (congrArg (fun a ↦ eY.hom ≫ a) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm
      _ = ηY.app (qY.obj I) ≫ ρ.app (LY.obj (qY.obj I)) ≫ RX.map rI := by
        exact congrArg (fun a ↦ a ≫ ρ.app (LY.obj (qY.obj I)) ≫ RX.map rI)
          (Functor.rightDerivedKInjectiveModelIso_localized_unit FY LY RY ηY ιY)
      _ = raw ≫ ηX.app (qX.obj J) := by
        simpa only [Category.assoc] using
          Functor.exactDerivedDesc_model_fac ΓY P ΓX RX ηX RY ηY α
            (qY.obj I) (qX.obj J) th
  let ev := Localization.isoOfHom LX
    (HomotopyCategory.quasiIso ShX (ComplexShape.up ℤ)) (qX.map ιX)
      (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  haveI : IsIso vX := by
    change IsIso ev.hom
    infer_instance
  haveI : IsIso (RX.map vX) := by infer_instance
  apply (cancel_mono (RX.map vX)).1
  calc
    (eY.hom ≫ ρ.app (LY.obj (qY.obj K)) ≫ RX.map aK) ≫ RX.map vX =
        eY.hom ≫ ρ.app (LY.obj (qY.obj K)) ≫ RX.map (aK ≫ vX) := by
      rw [RX.map_comp]
      simp only [Category.assoc]
    _ = raw ≫ ηX.app (qX.obj J) := hm
    _ = (raw ≫ eX.hom) ≫ RX.map vX :=
      (congrArg (fun a ↦ raw ≫ a)
        (Functor.rightDerivedKInjectiveModelIso_localized_unit FX LX RX ηX ιX).symm).trans
          (Category.assoc _ _ _).symm

/-- Every integer cohomology reader retains the same literal supplied-model
map through canonical unbounded restriction. -/
theorem canonicalExactDerivedDesc_model_cohomology_square
    {K I : CochainComplex ShY ℤ} {J : CochainComplex ShX ℤ}
    (ιY : K ⟶ I) (ιX : Pc.obj K ⟶ J) (t : Pc.obj I ⟶ J)
    [QuasiIso ιY] [QuasiIso ιX] [I.IsKInjective] [J.IsKInjective]
    (h : Homotopy (Pc.map ιY ≫ t) ιX) (n : ℤ) :
    let Hn := DerivedCategory.homologyFunctor Ab n
    let eY := Functor.rightDerivedKInjectiveModelIso FY LY RY ηY ιY
    let eX := Functor.rightDerivedKInjectiveModelIso FX LX RX ηX ιX
    let th := (P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I ≫ qX.map t
    let aK := P.mapDerivedCategoryFactorsh.hom.app (qY.obj K) ≫
      LX.map ((P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K)
    let raw := LAb.map
      ((α.mapHomotopyCategory (ComplexShape.up ℤ) ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ ΓX))
          (ComplexShape.up ℤ)).inv).app (qY.obj I)) ≫ FX.map th
    Hn.map eY.hom ≫ Hn.map (ρ.app (LY.obj (qY.obj K))) ≫ Hn.map (RX.map aK) =
      Hn.map raw ≫ Hn.map eX.hom := by
  let Hn := DerivedCategory.homologyFunctor Ab n
  simpa only [Functor.map_comp] using
    congrArg Hn.map (canonicalExactDerivedDesc_model_square F G H τ ιY ιX t h)

end CategoryTheory.Functor
