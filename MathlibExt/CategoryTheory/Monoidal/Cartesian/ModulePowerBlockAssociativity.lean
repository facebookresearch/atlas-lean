/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePowerBlockSplit

/-! # Associativity of the block splitting of a chosen internal module power -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped RingObj

namespace CategoryTheory.ModuleObjCat.FinitePower

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

/-- The forward Cartesian associator on the actual binary products of internal modules.
The three components are the three nested binary projections. -/
def binaryProductAssocHom (U V W : ModuleObjCat R) :
    binaryProduct (binaryProduct U V) W ⟶ binaryProduct U (binaryProduct V W) :=
  binaryProductLift
    (binaryProductFst (binaryProduct U V) W ≫ binaryProductFst U V)
    (binaryProductLift
      (binaryProductFst (binaryProduct U V) W ≫ binaryProductSnd U V)
      (binaryProductSnd (binaryProduct U V) W))

/-- The module reassociation has the ambient Cartesian associator as its carrier map. -/
theorem binaryProductAssocHom_hom (U V W : ModuleObjCat R) :
    (binaryProductAssocHom U V W).hom = (α_ U.X V.X W.X).hom := by
  simp only [binaryProductAssocHom, binaryProductLift_hom, comp_hom,
    binaryProductFst_hom, binaryProductSnd_hom, binaryProduct_X]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, associator_hom_fst]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_snd, lift_fst, Category.assoc, associator_hom_snd_fst]
    · rw [lift_snd, lift_snd, Category.assoc, associator_hom_snd_snd]

variable (M Z : ModuleObjCat R) (hZ : IsTerminal Z.X)

local notation "P[" n "]" => power M Z n

/-- Splitting off the last block and then splitting the first two blocks agrees, after
Cartesian reassociation, with reindexing by `Nat.add_assoc` and splitting off the first block.
Both sides use the same chosen powers, including the specified module at rank zero. -/
theorem blockSplitIso_assoc (l m n : ℕ) :
    (blockSplitIso M Z hZ (l + m) n).hom ≫
      binaryProductLift
        (binaryProductFst P[l + m] P[n] ≫ (blockSplitIso M Z hZ l m).hom)
        (binaryProductSnd P[l + m] P[n]) ≫ binaryProductAssocHom P[l] P[m] P[n] =
    moduleLift M Z hZ (l + (m + n))
        (fun i ↦ projection M Z ((l + m) + n) (Fin.cast (Nat.add_assoc l m n).symm i)) ≫
      (blockSplitIso M Z hZ l (m + n)).hom ≫
      binaryProductLift (binaryProductFst P[l] P[m + n])
        (binaryProductSnd P[l] P[m + n] ≫ (blockSplitIso M Z hZ m n).hom) := by
  apply ModuleObjCat.hom_ext
  simp only [comp_hom, binaryProductLift_hom, binaryProductFst_hom, binaryProductSnd_hom,
    blockSplitIso_hom_carrier, binaryProductAssocHom_hom, moduleLift_hom, binaryProduct_X]
  apply CartesianMonoidalCategory.hom_ext
  · apply Fan.IsLimit.hom_ext (carrierIsLimit M Z hZ l)
    intro i
    have hi : Fin.castAdd n (Fin.castAdd m i) =
        Fin.cast (Nat.add_assoc l m n).symm (Fin.castAdd (m + n) i) := by
      apply Fin.ext
      simp
    simp only [fan_mk_proj, Category.assoc, associator_hom_fst_assoc, lift_fst_assoc,
      carrierLift_projection, hi]
  · apply CartesianMonoidalCategory.hom_ext
    · apply Fan.IsLimit.hom_ext (carrierIsLimit M Z hZ m)
      intro j
      have hj : Fin.castAdd n (Fin.natAdd l j) =
          Fin.cast (Nat.add_assoc l m n).symm (Fin.natAdd l (Fin.castAdd n j)) := by
        apply Fin.ext
        simp
      simp only [fan_mk_proj, Category.assoc, associator_hom_snd_fst_assoc,
        lift_fst_assoc, lift_snd_assoc, carrierLift_projection, hj]
    · apply Fan.IsLimit.hom_ext (carrierIsLimit M Z hZ n)
      intro k
      have hk : Fin.natAdd (l + m) k =
          Fin.cast (Nat.add_assoc l m n).symm (Fin.natAdd l (Fin.natAdd m k)) := by
        apply Fin.ext
        simp [Nat.add_assoc]
      simp only [fan_mk_proj, Category.assoc, associator_hom_snd_snd_assoc,
        lift_snd_assoc, carrierLift_projection, hk]

end CategoryTheory.ModuleObjCat.FinitePower
