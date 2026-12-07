/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct

/-!
# Finite powers in the category of internal modules

The powers of an internal module are iterated Cartesian products. The empty power is a
specified module whose carrier is terminal. The module fan and its carrier fan both limit,
with the same coordinate maps and with ambient pairing as the underlying module lift.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

/-- The iterated product of `M` starting at the specified module `Z`. -/
@[expose] def power (M Z : ModuleObjCat R) : ℕ → ModuleObjCat R
  | 0 => Z
  | n + 1 => binaryProduct M (power M Z n)

/-- The coordinate maps are the first binary projection and the successive tail projections. -/
def projection (M Z : ModuleObjCat R) : (n : ℕ) → Fin n → (power M Z n ⟶ M)
  | 0 => Fin.elim0
  | n + 1 => Fin.cases (binaryProductFst M (power M Z n))
      (fun i ↦ binaryProductSnd M (power M Z n) ≫ projection M Z n i)

variable (M Z : ModuleObjCat R) (hZ : IsTerminal Z.X)

private def toEmpty (P : ModuleObjCat R) : P ⟶ Z :=
  Hom.ofPointLaws (hZ.from P.X) (fun _ _ ↦ hZ.hom_ext _ _) (fun _ _ ↦ hZ.hom_ext _ _)

/-- Reconstruct a module arrow by iterated linear pairing, using the specified empty module. -/
def moduleLift {P : ModuleObjCat R} : (n : ℕ) → (Fin n → (P ⟶ M)) → (P ⟶ power M Z n)
  | 0, _ => toEmpty Z hZ P
  | n + 1, f => binaryProductLift (f 0) (moduleLift n (fun i ↦ f i.succ))

/-- Reconstruct a carrier arrow by iterated ambient pairing and the terminal arrow at rank zero. -/
def carrierLift {T : C} : (n : ℕ) → (Fin n → (T ⟶ M.X)) → (T ⟶ (power M Z n).X)
  | 0, _ => hZ.from T
  | n + 1, f => lift (f 0) (carrierLift n (fun i ↦ f i.succ))

/-- The underlying arrow of module reconstruction is the same ambient reconstruction. -/
theorem moduleLift_hom {P : ModuleObjCat R} (n : ℕ) (f : Fin n → (P ⟶ M)) :
    (moduleLift M Z hZ n f).hom = carrierLift M Z hZ n (fun i ↦ (f i).hom) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moduleLift, carrierLift, binaryProductLift_hom, ih]

/-- The ambient lift reads back each supplied coordinate through the actual module projection. -/
theorem carrierLift_projection {T : C} (n : ℕ) (f : Fin n → (T ⟶ M.X)) (i : Fin n) :
    carrierLift M Z hZ n f ≫ (projection M Z n i).hom = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change lift (f 0) (carrierLift M Z hZ n (fun i ↦ f i.succ)) ≫
        (binaryProductFst M (power M Z n)).hom = f 0
      rw [binaryProductFst_hom, lift_fst]
    · change lift (f 0) (carrierLift M Z hZ n (fun i ↦ f i.succ)) ≫
        (binaryProductSnd M (power M Z n) ≫ projection M Z n j).hom = f j.succ
      rw [comp_hom, binaryProductSnd_hom]
      change lift (f 0) (carrierLift M Z hZ n (fun i ↦ f i.succ)) ≫
        snd M.X (power M Z n).X ≫ (projection M Z n j).hom = f j.succ
      rw [← Category.assoc, lift_snd, ih]

include hZ in
private theorem carrier_ext {T : C} (n : ℕ) (x y : T ⟶ (power M Z n).X)
    (h : ∀ i, x ≫ (projection M Z n i).hom = y ≫ (projection M Z n i).hom) : x = y := by
  induction n with
  | zero => exact hZ.hom_ext _ _
  | succ n ih =>
    apply CartesianMonoidalCategory.hom_ext
    · have e := h 0
      change x ≫ (binaryProductFst M (power M Z n)).hom =
        y ≫ (binaryProductFst M (power M Z n)).hom at e
      rwa [binaryProductFst_hom] at e
    · apply ih
      intro j
      have e := h j.succ
      change x ≫ (binaryProductSnd M (power M Z n) ≫ projection M Z n j).hom =
        y ≫ (binaryProductSnd M (power M Z n) ≫ projection M Z n j).hom at e
      rw [comp_hom, binaryProductSnd_hom] at e
      let x' : T ⟶ M.X ⊗ (power M Z n).X := x
      let y' : T ⟶ M.X ⊗ (power M Z n).X := y
      change (x' ≫ snd _ _) ≫ (projection M Z n j).hom =
        (y' ≫ snd _ _) ≫ (projection M Z n j).hom
      rw [Category.assoc, Category.assoc]
      exact e

/-- The fan of actual underlying coordinate maps is a limit in the ambient category. -/
def carrierIsLimit (n : ℕ) :
    IsLimit (Fan.mk (power M Z n).X (fun i : Fin n ↦ (projection M Z n i).hom)) :=
  Fan.IsLimit.mk _ (fun s ↦ carrierLift M Z hZ n s.proj)
    (fun s i ↦ carrierLift_projection M Z hZ n s.proj i)
    (fun s f hf ↦ carrier_ext M Z hZ n f _ (fun i ↦
      (hf i).trans (carrierLift_projection M Z hZ n s.proj i).symm))

/-- The constructed power is a limit of the constant family of module objects. -/
def moduleIsLimit (n : ℕ) : IsLimit (Fan.mk (power M Z n) (projection M Z n)) := by
  have fac (P : ModuleObjCat R) (f : Fin n → (P ⟶ M)) (i : Fin n) :
      moduleLift M Z hZ n f ≫ projection M Z n i = f i := by
    apply hom_ext
    rw [comp_hom, moduleLift_hom, carrierLift_projection]
  refine Fan.IsLimit.mk _ (fun s ↦ moduleLift M Z hZ n s.proj) (fun s i ↦ fac _ s.proj i) ?_
  intro s f hf
  apply hom_ext
  apply carrier_ext M Z hZ n
  intro i
  exact congrArg Hom.hom ((hf i).trans (fac _ s.proj i).symm)

end CategoryTheory.ModuleObjCat.FinitePower
