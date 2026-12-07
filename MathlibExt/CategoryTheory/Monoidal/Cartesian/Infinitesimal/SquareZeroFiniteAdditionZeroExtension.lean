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
# Inserting zero coordinates into finite disk sums

An injection of labels extends a tuple by the original zero disk point. The carrier sum
is unchanged, so the original admission domain is the pullback of the extended admission
domain along zero extension. The values of the two partial additions agree there.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  {I : Type w} {J : Type z} (e : I ↪ J)
  (c : Fan (fun _ : I ↦ firstOrderInfinitesimals R))
  {d : Fan (fun _ : J ↦ firstOrderInfinitesimals R)} (hd : IsLimit d)

/-- Extend a tuple of disk coordinates along an injection by using the zero point at every
label outside the image. The target is the vertex of the supplied product fan. -/
def zeroExtendDiskTuple : c.pt ⟶ d.pt :=
  Fan.IsLimit.lift hd (Function.extend e (fun i ↦ c.proj i) (fun _ ↦ toUnit c.pt ≫ zero R))

/-- At a label in the image, zero extension retains the original disk coordinate. -/
@[simp] theorem zeroExtendDiskTuple_proj_image (i : I) :
    zeroExtendDiskTuple R e c hd ≫ d.proj (e i) = c.proj i := by
  rw [zeroExtendDiskTuple, Fan.IsLimit.fac, e.injective.extend_apply]

/-- At a label outside the image, zero extension is the original zero disk point. -/
theorem zeroExtendDiskTuple_proj_outside (j : J) (hj : j ∉ Set.range e) :
    zeroExtendDiskTuple R e c hd ≫ d.proj j = toUnit c.pt ≫ zero R := by
  rw [zeroExtendDiskTuple, Fan.IsLimit.fac, Function.extend_apply' _ _ _ hj]

variable [Fintype I] [Fintype J]

/-- The actual carrier sum is unchanged by extending a finite disk tuple by zeros. -/
theorem zeroExtendDiskTuple_carrierSum :
    zeroExtendDiskTuple R e c hd ≫ finiteCarrierSum R d = finiteCarrierSum R c := by
  let p := zeroExtendDiskTuple R e c hd
  let precomp : (d.pt ⟶ R) →+ (c.pt ⟶ R) :=
    { toFun := fun g ↦ p ≫ g
      map_zero' := AddMonObj.comp_zero _
      map_add' := fun _ _ ↦ AddMonObj.comp_add _ _ _ }
  calc
    p ≫ finiteCarrierSum R d = ∑ j, (p ≫ d.proj j) ≫ ι R :=
      (map_sum precomp (fun j ↦ d.proj j ≫ ι R) Finset.univ).trans
        (Finset.sum_congr rfl (fun _ _ ↦ (assoc _ _ _).symm))
    _ = ∑ j ∈ Finset.univ.map e, (p ≫ d.proj j) ≫ ι R := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hout : j ∉ Set.range e := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [zeroExtendDiskTuple_proj_outside R e c hd j hout, toUnit_zero_ι]
    _ = finiteCarrierSum R c := by
      rw [Finset.sum_map, finiteCarrierSum]
      exact Finset.sum_congr rfl (fun i _ ↦ by rw [zeroExtendDiskTuple_proj_image])

variable [DecidableEq I] [DecidableEq J]
  [HasPullback (finiteMixedSum R c) (0 : 𝟙_ C ⟶ R)]
  [HasPullback (finiteMixedSum R d) (0 : 𝟙_ C ⟶ R)]

/-- The native sum admission domain maps to the extended admission domain, taking the
zero-extended inputs and retaining the same disk-valued output. -/
@[no_expose]
def zeroExtendFiniteAddition : finiteAdditionDomain R c ⟶ finiteAdditionDomain R d :=
  (finiteAddition_isPullback R d).lift
    (finiteAdditionInput R c ≫ zeroExtendDiskTuple R e c hd) (finiteAddition R c) (by
      rw [assoc, zeroExtendDiskTuple_carrierSum, finiteAddition_ι])

/-- The domain map sends the native input projection to the zero-extended tuple. -/
theorem zeroExtendFiniteAddition_input :
    zeroExtendFiniteAddition R e c hd ≫ finiteAdditionInput R d =
      finiteAdditionInput R c ≫ zeroExtendDiskTuple R e c hd :=
  (finiteAddition_isPullback R d).lift_fst _ _ _

/-- The native additions agree after zero extension on the admission domains. -/
theorem zeroExtendFiniteAddition_add :
    zeroExtendFiniteAddition R e c hd ≫ finiteAddition R d = finiteAddition R c :=
  (finiteAddition_isPullback R d).lift_snd _ _ _

/-- The original admission domain is the pullback of the extended admission domain along
the zero-extension map of disk tuples. -/
theorem zeroExtendFiniteAddition_isPullback :
    IsPullback (finiteAdditionInput R c) (zeroExtendFiniteAddition R e c hd)
      (zeroExtendDiskTuple R e c hd) (finiteAdditionInput R d) := by
  have h : IsPullback (finiteAdditionInput R c) (finiteAddition R c)
      (zeroExtendDiskTuple R e c hd ≫ finiteCarrierSum R d) (ι R) := by
    rw [zeroExtendDiskTuple_carrierSum]
    exact finiteAddition_isPullback R c
  exact h.of_bot' (finiteAddition_isPullback R d)

end CategoryTheory.firstOrderInfinitesimals
