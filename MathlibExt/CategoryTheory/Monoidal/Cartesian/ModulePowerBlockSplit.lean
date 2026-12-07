/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Block splitting of finite internal module powers

The chosen power of length `m + n` splits into the native binary product of the
chosen powers of lengths `m` and `n`. The coordinate inclusions are `Fin.castAdd`
and `Fin.natAdd`. A block of length zero retains the supplied terminal-carrier module.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped RingObj

namespace CategoryTheory.ModuleObjCat.FinitePower

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (M Z : ModuleObjCat R) (hZ : IsTerminal Z.X)

local notation "P[" n "]" => power M Z n
local notation "B[" m "," n "]" => binaryProduct P[m] P[n]

private theorem lift_projection {L : ModuleObjCat R} (n : ℕ) (f : Fin n → (L ⟶ M)) (i : Fin n) :
    moduleLift M Z hZ n f ≫ projection M Z n i = f i := by
  apply ModuleObjCat.hom_ext
  rw [comp_hom, moduleLift_hom, carrierLift_projection]

private theorem pair_fst {L U V : ModuleObjCat R} (f : L ⟶ U) (g : L ⟶ V) :
    binaryProductLift f g ≫ binaryProductFst U V = f := by
  apply ModuleObjCat.hom_ext
  rw [comp_hom, binaryProductLift_hom, binaryProductFst_hom]
  change lift f.hom g.hom ≫ fst U.X V.X = f.hom
  exact lift_fst _ _

private theorem pair_snd {L U V : ModuleObjCat R} (f : L ⟶ U) (g : L ⟶ V) :
    binaryProductLift f g ≫ binaryProductSnd U V = g := by
  apply ModuleObjCat.hom_ext
  rw [comp_hom, binaryProductLift_hom, binaryProductSnd_hom]
  change lift f.hom g.hom ≫ snd U.X V.X = g.hom
  exact lift_snd _ _

private def split (m n : ℕ) : P[m + n] ⟶ B[m,n] :=
  binaryProductLift
    (moduleLift M Z hZ m (fun i ↦ projection M Z (m + n) (Fin.castAdd n i)))
    (moduleLift M Z hZ n (fun j ↦ projection M Z (m + n) (Fin.natAdd m j)))

private def join (m n : ℕ) : B[m,n] ⟶ P[m + n] :=
  moduleLift M Z hZ (m + n) (Fin.append
    (fun i ↦ binaryProductFst P[m] P[n] ≫ projection M Z m i)
    (fun j ↦ binaryProductSnd P[m] P[n] ≫ projection M Z n j))

private theorem split_left (m n : ℕ) (i : Fin m) :
    split M Z hZ m n ≫ binaryProductFst P[m] P[n] ≫ projection M Z m i =
      projection M Z (m + n) (Fin.castAdd n i) := by
  rw [← Category.assoc, split, pair_fst, lift_projection]

private theorem split_right (m n : ℕ) (j : Fin n) :
    split M Z hZ m n ≫ binaryProductSnd P[m] P[n] ≫ projection M Z n j =
      projection M Z (m + n) (Fin.natAdd m j) := by
  rw [← Category.assoc, split, pair_snd, lift_projection]

private theorem join_left (m n : ℕ) (i : Fin m) :
    join M Z hZ m n ≫ projection M Z (m + n) (Fin.castAdd n i) =
      binaryProductFst P[m] P[n] ≫ projection M Z m i := by
  rw [join, lift_projection, Fin.append_left]

private theorem join_right (m n : ℕ) (j : Fin n) :
    join M Z hZ m n ≫ projection M Z (m + n) (Fin.natAdd m j) =
      binaryProductSnd P[m] P[n] ≫ projection M Z n j := by
  rw [join, lift_projection, Fin.append_right]

/-- The original finite power splits into the native binary product of the two block powers.
The inverse appends the original block coordinates. Both powers use the same supplied
terminal-carrier module at length zero. -/
def blockSplitIso (m n : ℕ) : P[m + n] ≅ B[m,n] where
  hom := split M Z hZ m n
  inv := join M Z hZ m n
  hom_inv_id := by
    apply Fan.IsLimit.hom_ext (moduleIsLimit M Z hZ (m + n))
    change ∀ k, (split M Z hZ m n ≫ join M Z hZ m n) ≫ projection M Z (m + n) k =
      𝟙 _ ≫ projection M Z (m + n) k
    refine Fin.addCases ?_ ?_
    · intro i
      rw [Category.assoc, join_left, Category.id_comp, split_left]
    · intro j
      rw [Category.assoc, join_right, Category.id_comp, split_right]
  inv_hom_id := by
    apply BinaryFan.IsLimit.hom_ext (binaryProductIsLimit P[m] P[n])
    · apply Fan.IsLimit.hom_ext (moduleIsLimit M Z hZ m)
      intro i
      change ((join M Z hZ m n ≫ split M Z hZ m n) ≫ binaryProductFst P[m] P[n]) ≫
          projection M Z m i = (𝟙 _ ≫ binaryProductFst P[m] P[n]) ≫ projection M Z m i
      simp only [Category.assoc, Category.id_comp, split_left, join_left]
    · apply Fan.IsLimit.hom_ext (moduleIsLimit M Z hZ n)
      intro j
      change ((join M Z hZ m n ≫ split M Z hZ m n) ≫ binaryProductSnd P[m] P[n]) ≫
          projection M Z n j = (𝟙 _ ≫ binaryProductSnd P[m] P[n]) ≫ projection M Z n j
      simp only [Category.assoc, Category.id_comp, split_right, join_right]

/-- The carrier of the forward splitting is the ambient pairing of the original two
finite-power lifts, using the left and right inclusions of the coordinate sets. -/
theorem blockSplitIso_hom_carrier (m n : ℕ) :
    (blockSplitIso M Z hZ m n).hom.hom = lift
      (carrierLift M Z hZ m (fun i ↦ (projection M Z (m + n) (Fin.castAdd n i)).hom))
      (carrierLift M Z hZ n (fun j ↦ (projection M Z (m + n) (Fin.natAdd m j)).hom)) := by
  change (split M Z hZ m n).hom = _
  simp only [split, binaryProductLift_hom, moduleLift_hom]
  rfl

/-- The carrier of the inverse splitting is the original ambient lift on the appended
coordinates, using the original Cartesian projections to the two blocks. -/
theorem blockSplitIso_inv_carrier (m n : ℕ) :
    (blockSplitIso M Z hZ m n).inv.hom = carrierLift M Z hZ (m + n) (Fin.append
      (fun i ↦ fst P[m].X P[n].X ≫ (projection M Z m i).hom)
      (fun j ↦ snd P[m].X P[n].X ≫ (projection M Z n j).hom)) := by
  change (join M Z hZ m n).hom = _
  rw [join, moduleLift_hom]
  apply congrArg (carrierLift M Z hZ (m + n))
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp only [Fin.append_left, comp_hom, binaryProductFst_hom]
    rfl
  · intro j
    simp only [Fin.append_right, comp_hom, binaryProductSnd_hom]
    rfl

end CategoryTheory.ModuleObjCat.FinitePower
