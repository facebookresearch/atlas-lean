/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationMap
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Original-coefficient criteria for principal Tor maps

The actual principal Tor computation reconstructs every class from its
original annihilated coefficient. A presentation map has zero image
precisely when its degree-one scalar kills that coefficient. Its image,
monicity and epicity therefore have explicit coefficient criteria.

Linear coefficient maps have corresponding image criteria. In particular,
an injective coefficient map induces a monic first Tor map for a regular
principal quotient. Surjectivity requires lifts which are themselves
annihilated; ordinary surjectivity of the coefficient map is insufficient.
All statements concern the existing native derived maps and their actual
connecting-normalized readers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R] (N : ModuleCat.{max u v} R)

/-- Every actual first-derived class is reconstructed from its original coefficient reader. -/
theorem principalRightTorOneClass_of_read (a : R) (ha : IsLeftRegular a)
    (x : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R a)) :
    principalRightTorOneClass.{u, v} R N a ha
        ((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).val
        ((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).property = x := by
  apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R N a ha).hom).1
    (by infer_instance)
  rw [principalRightTorOneClass_read]

/-- Zero image is detected on the same original coefficient, before any quotient of it. -/
theorem principalRightTorPresentationMap_zero_iff (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (x : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R a)) :
    principalRightTorPresentationMap.{u, v} R N a b r s h x = 0 ↔
      r • ((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).val = 0 := by
  have hx := principalRightTorPresentationMap_read.{u, v} R N a b r s h ha hb x
  constructor
  · intro hz
    rw [hz, map_zero] at hx
    exact hx.symm
  · intro hz
    apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R N b hb).hom).1
      (by infer_instance)
    rw [map_zero]
    apply Subtype.ext
    exact hx.trans hz

/-- The image consists of the degree-one images of actual annihilated source coefficients. -/
theorem principalRightTorPresentationMap_image_iff (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (y : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R b)) :
    (∃ x, principalRightTorPresentationMap.{u, v} R N a b r s h x = y) ↔
      ∃ n : N, a • n = 0 ∧
        r • n = ((principalRightTorOneIso.{u, v} R N b hb).hom.hom y).val := by
  constructor
  · rintro ⟨x, hxy⟩
    refine ⟨((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).val,
      ((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).property, ?_⟩
    have hx := principalRightTorPresentationMap_read.{u, v} R N a b r s h ha hb x
    rw [hxy] at hx
    exact hx.symm
  · rintro ⟨n, hn, hy⟩
    refine ⟨principalRightTorOneClass.{u, v} R N a ha n hn, ?_⟩
    apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R N b hb).hom).1
      (by infer_instance)
    apply Subtype.ext
    rw [principalRightTorPresentationMap_read, principalRightTorOneClass_read]
    exact hy

/-- Monicity means that `r` kills no nonzero original `a`-annihilated coefficient. -/
theorem principalRightTorPresentationMap_mono_iff (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    Mono (principalRightTorPresentationMap.{u, v} R N a b r s h) ↔
      ∀ n : N, a • n = 0 → r • n = 0 → n = 0 := by
  rw [AddCommGrpCat.mono_iff_injective]
  constructor
  · intro hi n hn hr
    have hz : principalRightTorPresentationMap.{u, v} R N a b r s h
        (principalRightTorOneClass R N a ha n hn) = 0 := by
      apply (principalRightTorPresentationMap_zero_iff R N a b r s h ha hb _).2
      simpa only [principalRightTorOneClass_read] using hr
    have he := principalRightTorOneClass_read.{u, v} R N a ha n hn
    have hc := hi (by simpa only [map_zero] using hz)
    rw [hc, map_zero] at he
    exact (congrArg Subtype.val he).symm
  · intro hk x y hxy
    have hz : principalRightTorPresentationMap.{u, v} R N a b r s h (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hr := (principalRightTorPresentationMap_zero_iff R N a b r s h ha hb _).1 hz
    have he : (principalRightTorOneIso.{u, v} R N a ha).hom.hom (x - y) = 0 := by
      apply Subtype.ext
      exact hk _ ((principalRightTorOneIso.{u, v} R N a ha).hom.hom (x - y)).property hr
    have hi := (AddCommGrpCat.mono_iff_injective
      (principalRightTorOneIso.{u, v} R N a ha).hom).1 (by infer_instance)
    exact sub_eq_zero.mp (hi (by simpa only [map_zero] using he))

/-- Epicity requires an annihilated source preimage for every annihilated target coefficient. -/
theorem principalRightTorPresentationMap_epi_iff (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    Epi (principalRightTorPresentationMap.{u, v} R N a b r s h) ↔
      ∀ n : N, b • n = 0 → ∃ m : N, a • m = 0 ∧ r • m = n := by
  rw [AddCommGrpCat.epi_iff_surjective]
  constructor
  · intro hs n hn
    have hi := (principalRightTorPresentationMap_image_iff R N a b r s h ha hb
      (principalRightTorOneClass R N b hb n hn)).1 (hs _)
    simpa only [principalRightTorOneClass_read] using hi
  · intro hs y
    apply (principalRightTorPresentationMap_image_iff R N a b r s h ha hb y).2
    exact hs _ ((principalRightTorOneIso.{u, v} R N b hb).hom.hom y).property

/-- Both original-coefficient conditions characterize invertibility of the actual map. -/
theorem principalRightTorPresentationMap_isIso_iff (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    IsIso (principalRightTorPresentationMap.{u, v} R N a b r s h) ↔
      (∀ n : N, a • n = 0 → r • n = 0 → n = 0) ∧
      (∀ n : N, b • n = 0 → ∃ m : N, a • m = 0 ∧ r • m = n) := by
  constructor
  · intro hi
    letI originalIso := hi
    exact ⟨(principalRightTorPresentationMap_mono_iff R N a b r s h ha hb).1 inferInstance,
      (principalRightTorPresentationMap_epi_iff R N a b r s h ha hb).1 inferInstance⟩
  · rintro ⟨hm, he⟩
    letI sourceMono : Mono (principalRightTorPresentationMap.{u, v} R N a b r s h) :=
      (principalRightTorPresentationMap_mono_iff R N a b r s h ha hb).2 hm
    letI targetEpi : Epi (principalRightTorPresentationMap.{u, v} R N a b r s h) :=
      (principalRightTorPresentationMap_epi_iff R N a b r s h ha hb).2 he
    infer_instance

section Coefficient

variable {N' : ModuleCat.{max u v} R} (g : N ⟶ N')

/-- The actual first-derived coefficient map reads the unchanged original linear map. -/
theorem principalRightTorCoefficient_read (a : R) (ha : IsLeftRegular a)
    (x : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R a)) :
    ((principalRightTorOneIso.{u, v} R N' a ha).hom.hom
      ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{u, v} R a) x)).val =
      g.hom ((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).val := by
  have hx := ConcreteCategory.congr_hom
    (principalRightTorOneIso_coefficient.{u, v} R N a ha g) x
  exact congrArg Subtype.val hx

/-- A coefficient preimage must retain the original scalar-annihilation equation. -/
theorem principalRightTorCoefficient_image_iff (a : R) (ha : IsLeftRegular a)
    (y : ((rightTensorGroup.{u, v} R N').leftDerived 1).obj (quotient.{u, v} R a)) :
    (∃ x, (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
      (quotient.{u, v} R a) x = y) ↔
      ∃ n : N, a • n = 0 ∧
        g.hom n = ((principalRightTorOneIso.{u, v} R N' a ha).hom.hom y).val := by
  constructor
  · rintro ⟨x, hxy⟩
    refine ⟨((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).val,
      ((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).property, ?_⟩
    have hx := principalRightTorCoefficient_read.{u, v} R N g a ha x
    rw [hxy] at hx
    exact hx.symm
  · rintro ⟨n, hn, hy⟩
    refine ⟨principalRightTorOneClass.{u, v} R N a ha n hn, ?_⟩
    apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R N' a ha).hom).1
      (by infer_instance)
    apply Subtype.ext
    rw [principalRightTorCoefficient_read, principalRightTorOneClass_read]
    exact hy

/-- The first Tor coefficient map preserves every original coefficient monomorphism. -/
theorem principalRightTorCoefficient_mono (a : R) (ha : IsLeftRegular a) [Mono g] :
    Mono ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
      (quotient.{u, v} R a)) := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  intro x y hxy
  apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R N a ha).hom).1
    (by infer_instance)
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective g).1 inferInstance
  have hx := principalRightTorCoefficient_read.{u, v} R N g a ha x
  have hy := principalRightTorCoefficient_read.{u, v} R N g a ha y
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- Ordinary surjectivity alone is replaced by the exact annihilated-lift criterion. -/
theorem principalRightTorCoefficient_epi_iff (a : R) (ha : IsLeftRegular a) :
    Epi ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
      (quotient.{u, v} R a)) ↔
      ∀ n : N', a • n = 0 → ∃ m : N, a • m = 0 ∧ g.hom m = n := by
  rw [AddCommGrpCat.epi_iff_surjective]
  constructor
  · intro hs n hn
    have hi := (principalRightTorCoefficient_image_iff R N g a ha
      (principalRightTorOneClass R N' a ha n hn)).1 (hs _)
    simpa only [principalRightTorOneClass_read] using hi
  · intro hs y
    apply (principalRightTorCoefficient_image_iff R N g a ha y).2
    exact hs _ ((principalRightTorOneIso.{u, v} R N' a ha).hom.hom y).property

end Coefficient

end ModuleCat.RegularElement
