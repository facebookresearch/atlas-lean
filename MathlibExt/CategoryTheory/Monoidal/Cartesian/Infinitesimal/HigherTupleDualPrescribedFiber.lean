/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-!
# The fiber of dual-number augmentation at a higher tuple

With the scalar coefficients prescribed, the epsilon coefficients satisfy one
linear equation per defining word. The sum is over positions, so repeated labels
contribute with their full multiplicity.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

variable {R : CommRingObjCat (Type u)} {T : Type u}

private theorem prod_dual_mk {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → (T ⟶ R.X)) :
    (∏ j ∈ s, dualNumberObj.mk (a j) (b j)) =
      dualNumberObj.mk (∏ j ∈ s, a j) (∑ j ∈ s, b j * ∏ l ∈ s.erase j, a l) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, dualNumberObj.one_eq_mk]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, dualNumberObj.mk_mul_mk, Finset.prod_insert hi,
      Finset.sum_insert hi, Finset.erase_insert hi, add_comm, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun h ↦ hi (Finset.erase_subset j s h))]
    ac_rfl

variable (k n : ℕ)

local notation "L" => higherInfinitesimalsTuple R.X k n
local notation "Lε" => higherInfinitesimalsTuple (dualNumberObj R.X) k n
local notation "aug" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom R.X) :
    CommRingObjCat.mk (dualNumberObj R.X) ⟶ R)
local notation "scalar[" y "," i "]" => y ≫ coord R.X k n i
local notation "eps[" x "," i "]" => x ≫ coord (dualNumberObj R.X) k n i ≫ dualNumberObj.sndHom R.X
local notation "word[" y "," b "," w "]" =>
  (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, scalar[y,w l])

/-- The fiber of the native augmentation over a prescribed generalized scalar tuple is
classified by its epsilon coefficients satisfying the linearized word equations. The inverse
lifts the scalar coordinates paired with those epsilon coefficients into the original locus. -/
def dualPrescribedFiberEquiv (y : T ⟶ L) :
    {x : T ⟶ Lε // x ≫ map k n aug = y} ≃
      {b : Fin n → (T ⟶ R.X) // ∀ w : Fin (k + 1) → Fin n, word[y,b,w] = 0} := by
  have constant (x : T ⟶ Lε) (h : x ≫ map k n aug = y) (i : Fin n) :
      (x ≫ coord (dualNumberObj R.X) k n i) ≫ dualNumberObj.fstHom R.X = scalar[y,i] := by
    calc
      _ = x ≫ (coord (dualNumberObj R.X) k n i ≫ dualNumberObj.fstHom R.X) :=
        Category.assoc _ _ _
      _ = x ≫ (map k n aug ≫ coord R.X k n i) :=
        congrArg (fun p ↦ x ≫ p) (map_coord k n aug i).symm
      _ = scalar[y,i] := (Category.assoc _ _ _).symm.trans
        (congrArg (fun p ↦ p ≫ coord R.X k n i) h)
  let entry (b : Fin n → (T ⟶ R.X)) (i : Fin n) := dualNumberObj.mk (scalar[y,i]) (b i)
  have eqword (b : Fin n → (T ⟶ R.X)) (w : Fin (k + 1) → Fin n) :
      (∏ j, entry b (w j)) = dualNumberObj.mk 0 word[y,b,w] := by
    unfold entry
    rw [prod_dual_mk, prod_coord]
  have entries (x : T ⟶ Lε) (h : x ≫ map k n aug = y) (i : Fin n) :
      entry (fun j ↦ eps[x,j]) i = x ≫ coord (dualNumberObj R.X) k n i := by
    change dualNumberObj.mk (scalar[y,i]) (eps[x,i]) = _
    rw [← constant x h i, ← Category.assoc, dualNumberObj.mk_fstHom_sndHom]
  have solution (b : Fin n → (T ⟶ R.X))
      (hb : ∀ w : Fin (k + 1) → Fin n, word[y,b,w] = 0) (w : Fin (k + 1) → Fin n) :
      (∏ j, entry b (w j)) = 0 := by
    rw [eqword, hb, ← dualNumberObj.zero_eq_mk]
  refine
    { toFun := fun x ↦ ⟨fun i ↦ eps[x.val,i], ?_⟩
      invFun := fun b ↦ ⟨lift (dualNumberObj R.X) k n (entry b.val) (solution b.val b.property), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro w
    have hz : (∏ j, entry (fun i ↦ eps[x.val,i]) (w j)) = 0 := by
      simpa only [entries x.val x.property] using prod_coord (dualNumberObj R.X) k n x.val w
    have hs := congrArg (fun f : T ⟶ dualNumberObj R.X ↦ f ≫ dualNumberObj.sndHom R.X)
      ((eqword (fun i ↦ eps[x.val,i]) w).symm.trans hz)
    rw [dualNumberObj.mk_sndHom, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at hs
    exact hs
  · apply hom_ext R.X k n
    intro i
    rw [Category.assoc, map_coord, ← Category.assoc, lift_coord]
    exact dualNumberObj.mk_fstHom _ _
  · intro x
    apply Subtype.ext
    apply hom_ext (dualNumberObj R.X) k n
    intro i
    rw [lift_coord]
    exact entries x.val x.property i
  · intro b
    apply Subtype.ext
    funext i
    change lift (dualNumberObj R.X) k n (entry b.val) (solution b.val b.property) ≫
      coord (dualNumberObj R.X) k n i ≫ dualNumberObj.sndHom R.X = b.val i
    rw [← Category.assoc, lift_coord]
    exact dualNumberObj.mk_sndHom _ _

end CategoryTheory.higherInfinitesimalsTuple
