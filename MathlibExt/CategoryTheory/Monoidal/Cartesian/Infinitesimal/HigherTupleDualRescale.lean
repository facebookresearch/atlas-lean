/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-! # Diagonal unit rescaling of prescribed dual-number fibers -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

private theorem linearWord_rescale {S : Type*} [CommRing S] {J I : Type*} [Fintype J]
    [DecidableEq J] (a b c : I → S) (w : J → I) :
    (∑ j, (c (w j) * b (w j)) * ∏ l ∈ Finset.univ.erase j, c (w l) * a (w l)) =
      (∏ l, c (w l)) * (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, a (w l)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun l ↦ c (w l)) hj]
  ac_rfl

variable {R : CommRingObjCat (Type u)} {T : Type u} (k n : ℕ)

local notation "L" => higherInfinitesimalsTuple R.X k n
local notation "E" => dualNumberObj (CommRingObjCat.X R)
local notation "Lε" => higherInfinitesimalsTuple E k n
local notation "aug" => (CommRingObjCat.Hom.mk (dualNumberObj.fstHom R.X) :
  CommRingObjCat.mk E ⟶ R)
local notation "a[" y "," i "]" => y ≫ coord R.X k n i
local notation "a[" y "]" => (fun i ↦ a[y,i])
local notation "word[" a "," b "," w "]" =>
  (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, a (w l))
local notation "Fiber[" y "]" => {x : T ⟶ Lε // x ≫ map k n aug = y}

/-- Independently rescaling each scalar coordinate by a unit of the generalized-element ring
transports the original augmentation fiber to the fiber over the rescaled scalar tuple.
Under `dualPrescribedFiberEquiv`, this bijection multiplies each epsilon coordinate by the
same unit. Its inverse multiplies by the inverse units. In the linearized constraints, the
multiplier is the product over word positions, so repeated labels contribute repeatedly. -/
def dualPrescribedFiberRescale (y : T ⟶ L) (units : Fin n → (T ⟶ R.X)ˣ) :
    let z := lift R.X k n (fun i ↦ (units i : T ⟶ R.X) * a[y,i]) (fun w ↦ by
      rw [Finset.prod_mul_distrib, prod_coord, mul_zero])
    {e : Fiber[y] ≃ Fiber[z] // ∀ x i,
      (dualPrescribedFiberEquiv k n z (e x)).val i =
        (units i : T ⟶ R.X) * (dualPrescribedFiberEquiv k n y x).val i} := by
  intro z
  let c (i : Fin n) : T ⟶ R.X := units i
  let d (i : Fin n) : T ⟶ R.X := ↑((units i)⁻¹)
  have z_coord (i : Fin n) : a[z,i] = c i * a[y,i] := lift_coord R.X k n _ _ i
  have y_coord (i : Fin n) : a[y,i] = d i * a[z,i] := by
    rw [z_coord]
    exact (Units.inv_mul_cancel_left (units i) _).symm
  let e :
      {b : Fin n → (T ⟶ R.X) // ∀ w : Fin (k + 1) → Fin n, word[a[y],b,w] = 0} ≃
      {b : Fin n → (T ⟶ R.X) // ∀ w : Fin (k + 1) → Fin n, word[a[z],b,w] = 0} :=
    { toFun := fun b ↦ ⟨fun i ↦ c i * b.val i, fun w ↦ by
        simp only [z_coord]
        rw [linearWord_rescale a[y] b.val c w, b.property w, mul_zero]⟩
      invFun := fun b ↦ ⟨fun i ↦ d i * b.val i, fun w ↦ by
        simp only [y_coord]
        rw [linearWord_rescale a[z] b.val d w, b.property w, mul_zero]⟩
      left_inv := fun b ↦ Subtype.ext (funext fun i ↦ Units.inv_mul_cancel_left (units i) _)
      right_inv := fun b ↦ Subtype.ext (funext fun i ↦ Units.inv_mul_cancel_left (units i)⁻¹ _) }
  let source := dualPrescribedFiberEquiv k n y
  let into := dualPrescribedFiberEquiv k n z
  refine ⟨source.trans (e.trans into.symm), fun x i ↦ ?_⟩
  change (into (into.symm (e (source x)))).val i = _
  rw [Equiv.apply_symm_apply]
  rfl

end CategoryTheory.higherInfinitesimalsTuple
