/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFiniteAddition
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite disk sums after multiplication by one disk coordinate

Multiplying all coordinates by the same square-zero element kills their mixed products.
Thus the resulting tuple lies in the finite addition domain, even if the original tuple
was not admitted. Its sum reads as the fixed coordinate times the original carrier sum.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd toUnit lift_fst_assoc lift_snd_assoc
  tensorHom_fst_assoc tensorHom_snd_assoc)
open scoped CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  {I : Type w} (c : Fan (fun _ : I ↦ firstOrderInfinitesimals R))
  (hc : IsLimit c)

local notation "D" => firstOrderInfinitesimals R
local notation "pairAt[" i "]" =>
  CartesianMonoidalCategory.lift (fst D c.pt) (snd D c.pt ≫ c.proj i)

/-- Multiply each entry of the tuple by the disk coordinate in the first input. -/
def fixedDiskMulTuple : D ⊗ c.pt ⟶ c.pt :=
  hc.lift (Fan.mk _ (fun i ↦ pairAt[i] ≫ multiply R))

/-- Each projection is the original disk product at the corresponding pair of inputs. -/
@[reassoc]
theorem fixedDiskMulTuple_proj (i : I) :
    fixedDiskMulTuple R c hc ≫ c.proj i = pairAt[i] ≫ multiply R :=
  hc.fac _ ⟨i⟩

private theorem fixedDiskMulTuple_coord (i : I) :
    fixedDiskMulTuple R c hc ≫ c.proj i ≫ ι R =
      (fst D c.pt ≫ ι R) * (snd D c.pt ≫ c.proj i ≫ ι R) := by
  rw [fixedDiskMulTuple_proj_assoc, multiply_ι, MonObj.comp_mul,
    lift_fst_assoc, lift_snd_assoc, Category.assoc]

variable [Fintype I]

private theorem finiteCarrierSum_comp {X : C} (p : X ⟶ c.pt) :
    p ≫ finiteCarrierSum R c = ∑ i, p ≫ c.proj i ≫ ι R := by
  exact map_sum ((yonedaRingObj R).map p.op).hom _ _

private theorem multipliedCarrierSum :
    fixedDiskMulTuple R c hc ≫ finiteCarrierSum R c =
      (fst D c.pt ≫ ι R) * (snd D c.pt ≫ finiteCarrierSum R c) := by
  rw [finiteCarrierSum_comp, finiteCarrierSum_comp, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ fixedDiskMulTuple_coord R c hc i)

variable [DecidableEq I] [HasPullback (finiteMixedSum R c) (0 : 𝟙_ C ⟶ R)]

/-- The multiplied tuple is admitted on the entire product of the coefficient disk and the
input fan: its carrier sum is square-zero, because the common coefficient squares to zero. -/
def fixedDiskMulAdmission : D ⊗ c.pt ⟶ finiteAdditionDomain R c :=
  pullback.lift (fixedDiskMulTuple R c hc) (toUnit _) (by
    rw [AddMonObj.comp_zero, ← comp_finiteCarrierSum_mul_self, multipliedCarrierSum,
      mul_mul_mul_comm, comp_ι_mul_comp_ι, zero_mul])

/-- The admission lift has the literal multiplied tuple as its input projection. -/
@[reassoc]
theorem fixedDiskMulAdmission_input :
    fixedDiskMulAdmission R c hc ≫ finiteAdditionInput R c = fixedDiskMulTuple R c hc :=
  pullback.lift_fst _ _ _

/-- The admitted output reads as the common coefficient times the ordinary carrier sum. -/
@[reassoc]
theorem fixedDiskMulAdmission_sum_ι :
    fixedDiskMulAdmission R c hc ≫ finiteAddition R c ≫ ι R =
      (fst D c.pt ≫ ι R) * (snd D c.pt ≫ finiteCarrierSum R c) := by
  rw [finiteAddition_ι, ← Category.assoc, fixedDiskMulAdmission_input, multipliedCarrierSum]

/-- On the original admission domain, adding the multiplied tuple agrees with multiplying the
coefficient by the original disk sum. -/
theorem fixedDiskMulAdmission_sum_on_admitted :
    (𝟙 D ⊗ₘ finiteAdditionInput R c) ≫ fixedDiskMulAdmission R c hc ≫ finiteAddition R c =
      (𝟙 D ⊗ₘ finiteAddition R c) ≫ multiply R := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc]
  rw [fixedDiskMulAdmission_sum_ι]
  simp only [multiply_ι, MonObj.comp_mul,
    tensorHom_fst_assoc, tensorHom_snd_assoc, Category.id_comp, finiteAddition_ι]

end CategoryTheory.firstOrderInfinitesimals
