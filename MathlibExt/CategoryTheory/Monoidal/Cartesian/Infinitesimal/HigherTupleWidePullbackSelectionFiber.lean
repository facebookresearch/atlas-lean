/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection

/-!
# Fibers of factor selection in wide pullbacks of higher tuples

At any stage, a prescribed point of the selected limit fixes the base and every selected
factor. The fiber consists of agreement at repeated selections and a tuple over that
same base for each omitted factor. This description does not presume a lift exists.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w w'

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type w'} {T : C} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  (f : ∀ i, A i ⟶ B) (choose : J → I) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]

local notation "X" => (fun i ↦ higherInfinitesimalsTuple (CommRingObjCat.X (A i)) k n)

variable (t : WidePullbackCone (fun j ↦ map k n (f (choose j)))) (y : T ⟶ t.pt)

/-- A compatible choice of all omitted tuples over the actual base of a target point.
The repeated-position equation does not depend on the omitted choices. -/
@[ext]
structure WideTupleSelectionFiberData where
  omitted : ∀ i : { i : I // ∀ j, choose j ≠ i },
    { z : T ⟶ X i.val // z ≫ map k n (f i.val) = y ≫ t.base }
  repeated : ∀ j j' (h : choose j = choose j'),
    cast (congrArg (fun i ↦ T ⟶ X i) h) (y ≫ t.π j) = y ≫ t.π j'

variable (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s) (ht : IsLimit t)

local notation "Data" => WideTupleSelectionFiberData f choose k n t y
local notation "selection" => widePullbackTupleFactorMap f choose k n s t ht
local notation "Fiber" => { z : T ⟶ s.pt // z ≫ selection = y }

private theorem selectedRead (z : Fiber) (j : J) : y ≫ t.π j = z.val ≫ s.π (choose j) := by
  have hr := congrArg (fun p : T ⟶ t.pt ↦ p ≫ t.π j) z.property
  rw [Category.assoc, widePullbackTupleFactorMap_π] at hr
  exact hr.symm

private def readFiber (z : Fiber) : Data where
  omitted i := ⟨z.val ≫ s.π i.val, by
    have hb := congrArg (· ≫ t.base) z.property
    rw [Category.assoc, widePullbackTupleFactorMap_base] at hb
    rw [Category.assoc, s.condition, hb]⟩
  repeated j j' h := by
    rw [selectedRead f choose k n t y s ht z j, selectedRead f choose k n t y s ht z j']
    have aux {i i' : I} (e : i = i') :
        cast (congrArg (fun i ↦ T ⟶ X i) e) (z.val ≫ s.π i) = z.val ≫ s.π i' := by
      cases e
      rfl
    exact aux h

private noncomputable def assembleLeg (z : Data) (i : I) : T ⟶ X i := by
  classical
  exact if h : ∃ j, choose j = i then
    cast (congrArg (fun i ↦ T ⟶ X i) (Classical.choose_spec h)) (y ≫ t.π (Classical.choose h))
  else (z.omitted ⟨i, fun j hj ↦ h ⟨j, hj⟩⟩).val

private theorem assembleLeg_base (z : Data) (i : I) :
    assembleLeg f choose k n t y z i ≫ map k n (f i) = y ≫ t.base := by
  classical
  have transport {i i' : I} (h : i = i') (p : T ⟶ X i) :
      cast (congrArg (fun i ↦ T ⟶ X i) h) p ≫ map k n (f i') = p ≫ map k n (f i) := by
    cases h
    rfl
  unfold assembleLeg
  split
  · rename_i h
    rw [transport (Classical.choose_spec h), Category.assoc, t.condition]
  · rename_i h
    exact (z.omitted ⟨i, fun j hj ↦ h ⟨j, hj⟩⟩).property

private theorem assembleLeg_selected (z : Data) (j : J) :
    assembleLeg f choose k n t y z (choose j) = y ≫ t.π j := by
  classical
  unfold assembleLeg
  split
  · rename_i h
    exact z.repeated (Classical.choose h) j (Classical.choose_spec h)
  · rename_i h
    exact (h ⟨j, rfl⟩).elim

private theorem assembleLeg_omitted (z : Data) (i : { i : I // ∀ j, choose j ≠ i }) :
    assembleLeg f choose k n t y z i = (z.omitted i).val := by
  classical
  unfold assembleLeg
  rw [dite_eq_right (fun ⟨j, hj⟩ ↦ i.property j hj)]

private def assembleFiber (z : Data) : Fiber := by
  let w := WidePullbackCone.IsLimit.lift hs (y ≫ t.base) (assembleLeg f choose k n t y z)
    (assembleLeg_base f choose k n t y z)
  refine ⟨w, ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext ht
  · rw [Category.assoc, widePullbackTupleFactorMap_base]
    exact WidePullbackCone.IsLimit.lift_base hs _ _ _
  · intro j
    rw [Category.assoc, widePullbackTupleFactorMap_π]
    exact (WidePullbackCone.IsLimit.lift_π hs _ _ _ _).trans
      (assembleLeg_selected f choose k n t y z j)

/-- The actual stagewise fiber is equivalent to the data of all omitted choices over
its fixed base, with agreement of repeated selections. For an empty selector all
source factors are omitted, and the prescribed target still determines the base. -/
def wideTupleSelectionFiberEquiv : Fiber ≃ Data where
  toFun := readFiber f choose k n t y s ht
  invFun := assembleFiber f choose k n t y s hs ht
  left_inv z := by
    apply Subtype.ext
    apply WidePullbackCone.IsLimit.hom_ext hs
    · have hb := congrArg (· ≫ t.base) z.property
      rw [Category.assoc, widePullbackTupleFactorMap_base] at hb
      exact (WidePullbackCone.IsLimit.lift_base hs _ _ _).trans hb.symm
    · intro i
      refine (WidePullbackCone.IsLimit.lift_π hs _ _ _ i).trans ?_
      by_cases h : ∃ j, choose j = i
      · obtain ⟨j, rfl⟩ := h
        rw [assembleLeg_selected]
        exact selectedRead f choose k n t y s ht z j
      · let j : {i : I // ∀ j, choose j ≠ i} := ⟨i, fun l hl ↦ h ⟨l, hl⟩⟩
        exact assembleLeg_omitted f choose k n t y _ j
  right_inv z := by
    apply WideTupleSelectionFiberData.ext
    funext i
    apply Subtype.ext
    exact (WidePullbackCone.IsLimit.lift_π hs _ _ _ i.val).trans
      (assembleLeg_omitted f choose k n t y z i)

end CategoryTheory.higherInfinitesimalsTuple
