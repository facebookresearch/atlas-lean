/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFiniteAddition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reindexing the admission domain of a finite disk sum

A bijection of label sets gives mutually inverse maps of the native admission domains.
The maps reindex the actual disk tuples and leave the values of the partial additions unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit_unique)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  {I : Type w} {J : Type z} [Fintype I] [Fintype J]
  (e : I ≃ J) {c : Fan (fun _ : I ↦ firstOrderInfinitesimals R)}
  {d : Fan (fun _ : J ↦ firstOrderInfinitesimals R)}
  (hc : IsLimit c) (hd : IsLimit d)

local notation "tupleMap[" e ", " c ", " hd "]" =>
  Fan.IsLimit.lift hd (fun j ↦ Fan.proj c (Equiv.symm e j))

private theorem carrierSum_reindex :
    tupleMap[e, c, hd] ≫ finiteCarrierSum R d = finiteCarrierSum R c := by
  let p := tupleMap[e, c, hd]
  let precomp : (d.pt ⟶ R) →+ (c.pt ⟶ R) :=
    { toFun := fun g ↦ p ≫ g
      map_zero' := AddMonObj.comp_zero _
      map_add' := fun _ _ ↦ AddMonObj.comp_add _ _ _ }
  calc
    p ≫ finiteCarrierSum R d = ∑ j, (p ≫ d.proj j) ≫ ι R :=
      (map_sum precomp (fun j ↦ d.proj j ≫ ι R) Finset.univ).trans
        (Finset.sum_congr rfl (fun _ _ ↦ (assoc _ _ _).symm))
    _ = finiteCarrierSum R c := Fintype.sum_equiv e.symm _ _ (fun j ↦ by
      rw [Fan.IsLimit.fac])

omit [Fintype I] [Fintype J] in
private theorem tupleMap_inverse :
    tupleMap[e, c, hd] ≫ tupleMap[e.symm, d, hc] = 𝟙 c.pt := by
  apply Fan.IsLimit.hom_ext hc
  intro i
  simp only [assoc, Fan.IsLimit.fac, Equiv.symm_symm, Equiv.symm_apply_apply, id_comp]

variable [DecidableEq I] [DecidableEq J]
  [HasPullback (finiteMixedSum R c) (0 : 𝟙_ C ⟶ R)]
  [HasPullback (finiteMixedSum R d) (0 : 𝟙_ C ⟶ R)]

private def admissionMap : finiteAdditionDomain R c ⟶ finiteAdditionDomain R d :=
  (finiteAddition_isPullback R d).lift
    (finiteAdditionInput R c ≫ tupleMap[e, c, hd]) (finiteAddition R c) (by
      rw [assoc, carrierSum_reindex, finiteAddition_ι])

private theorem admissionMap_input :
    admissionMap R e hd ≫ finiteAdditionInput R d =
      finiteAdditionInput R c ≫ tupleMap[e, c, hd] :=
  (finiteAddition_isPullback R d).lift_fst _ _ _

private theorem admissionMap_inverse :
    admissionMap R e hd ≫ admissionMap R e.symm hc = 𝟙 (finiteAdditionDomain R c) := by
  apply pullback.hom_ext
  · change (admissionMap R e hd ≫ admissionMap R e.symm hc) ≫ finiteAdditionInput R c =
      𝟙 (finiteAdditionDomain R c) ≫ finiteAdditionInput R c
    rw [assoc, admissionMap_input, ← assoc, admissionMap_input, assoc, tupleMap_inverse,
      comp_id, id_comp]
  · exact toUnit_unique _ _

/-- A bijection of labels gives an isomorphism of the native sum admission domains of two
supplied product fans. Its maps are the original admission pullback lifts for the bijection
and its inverse, with the disk-valued sum unchanged. -/
@[no_expose]
def finiteAdditionReindexIso : finiteAdditionDomain R c ≅ finiteAdditionDomain R d where
  hom := admissionMap R e hd
  inv := admissionMap R e.symm hc
  hom_inv_id := admissionMap_inverse R e hc hd
  inv_hom_id := admissionMap_inverse R e.symm hd hc

/-- The two native projections of the forward map: reindex the input tuple by reading the
coordinate at `e.symm j` for each new label `j`, and retain the original disk sum. -/
theorem finiteAdditionReindexIso_hom_projections :
    (finiteAdditionReindexIso R e hc hd).hom ≫ finiteAdditionInput R d =
      finiteAdditionInput R c ≫ Fan.IsLimit.lift hd (fun j ↦ c.proj (e.symm j)) ∧
    (finiteAdditionReindexIso R e hc hd).hom ≫ finiteAddition R d = finiteAddition R c :=
  ⟨admissionMap_input R e hd, (finiteAddition_isPullback R d).lift_snd _ _ _⟩

/-- The two native projections of the inverse map: reindex the input tuple by reading the
coordinate at `e i` for each original label `i`, and retain the disk sum. -/
theorem finiteAdditionReindexIso_inv_projections :
    (finiteAdditionReindexIso R e hc hd).inv ≫ finiteAdditionInput R c =
      finiteAdditionInput R d ≫ Fan.IsLimit.lift hc (fun i ↦ d.proj (e i)) ∧
    (finiteAdditionReindexIso R e hc hd).inv ≫ finiteAddition R c = finiteAddition R d :=
  ⟨admissionMap_input R e.symm hc, (finiteAddition_isPullback R c).lift_snd _ _ _⟩

end CategoryTheory.firstOrderInfinitesimals
