/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Normalization of singleton homology under the actual shifts

The canonical homology reader of a singleton is compatible with its
native singleton-shift isomorphism and cohomology shift isomorphism.
The proof retains the original cycle and homology projections. In the
retained degree, the shifted singleton component is the canonical
identity of the coefficient object.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem singleShiftInverse_component (m a b : ℤ) (hab : m + a = b) (X : C) :
    let K := (singleFunctor C b).obj X
    let s := ((singleFunctors C).shiftIso m a b hab).inv.app X
    (singleObjXSelf (.up ℤ) a X).inv ≫ s.f a ≫
        (K.shiftFunctorObjXIso m a b (by simpa only [add_comm] using hab.symm)).hom =
      (singleObjXSelf (.up ℤ) b X).inv := by
  dsimp only
  obtain rfl : b = a + m := by simpa only [add_comm] using hab.symm
  simp [singleFunctors, HomologicalComplex.single, singleObjXSelf,
    singleObjXIsoOfEq, shiftFunctorObjXIso, XIsoOfEq]

/-- The original coefficient-to-homology map is unchanged by the native
singleton shift and the actual cohomology shift comparison. -/
@[reassoc]
theorem singleHomologyInverse_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    (singleObjHomologySelfIso (.up ℤ) a X).inv ≫
      homologyMap (((singleFunctors C).shiftIso m a b hab).inv.app X) a ≫
      ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).hom.app
        ((singleFunctor C b).obj X) =
      (singleObjHomologySelfIso (.up ℤ) b X).inv := by
  let Ka := (singleFunctor C a).obj X
  let Kb := (singleFunctor C b).obj X
  let s : Ka ⟶ Kb⟦m⟧ := ((singleFunctors C).shiftIso m a b hab).inv.app X
  let f : X ⟶ (Kb⟦m⟧).X a := (singleObjXSelf (.up ℤ) a X).inv ≫ s.f a
  have hf : f ≫ (Kb⟦m⟧).d a (a + 1) = 0 := by
    simp [Kb, shiftFunctor_obj_d']
  have hca : Ka.liftCycles (singleObjXSelf (.up ℤ) a X).inv (a + 1) rfl
      (by simp [Ka]) = (singleObjCyclesSelfIso (.up ℤ) a X).inv := by
    apply (cancel_mono (Ka.iCycles a)).1
    simp only [liftCycles_i, singleObjCyclesSelfIso_inv_iCycles]
  have hcb : Kb.liftCycles (singleObjXSelf (.up ℤ) b X).inv (b + 1) rfl
      (by simp [Kb]) = (singleObjCyclesSelfIso (.up ℤ) b X).inv := by
    apply (cancel_mono (Kb.iCycles b)).1
    simp only [liftCycles_i, singleObjCyclesSelfIso_inv_iCycles]
  have hc : (singleObjCyclesSelfIso (.up ℤ) a X).inv ≫ cyclesMap s a =
      (Kb⟦m⟧).liftCycles f (a + 1) rfl hf := by
    simpa only [hca, f] using
      (liftCycles_comp_cyclesMap (K := Ka) (L := Kb⟦m⟧) (i := a)
        (singleObjXSelf (.up ℤ) a X).inv (a + 1) rfl (by simp [Ka]) s)
  have hcomp : f ≫
      (Kb.shiftFunctorObjXIso m a b (by simpa only [add_comm] using hab.symm)).hom =
        (singleObjXSelf (.up ℤ) b X).inv := by
    simpa only [f, Category.assoc] using singleShiftInverse_component m a b hab X
  have hs := liftCycles_shift_homologyπ Kb (n := m) (i := a)
    f (a + 1) rfl hf b hab (b + 1) rfl
  have hs' : (Kb⟦m⟧).liftCycles f (a + 1) rfl hf ≫ (Kb⟦m⟧).homologyπ a =
      (singleObjCyclesSelfIso (.up ℤ) b X).inv ≫ Kb.homologyπ b ≫
        ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).inv.app Kb := by
    simpa only [hcomp, hcb] using hs
  change (singleObjHomologySelfIso (.up ℤ) a X).inv ≫ homologyMap s a ≫
    ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).hom.app Kb = _
  calc
    _ = ((Kb⟦m⟧).liftCycles f (a + 1) rfl hf ≫ (Kb⟦m⟧).homologyπ a) ≫
        ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).hom.app Kb := by
      rw [← singleObjCyclesSelfIso_inv_homologyπ (.up ℤ) a X]
      simp only [Category.assoc]
      rw [homologyπ_naturality_assoc, reassoc_of% hc]
    _ = _ := by
      simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
        singleObjCyclesSelfIso_inv_homologyπ] using
        congrArg (fun k => k ≫
          ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).hom.app Kb) hs'

/-- The canonical singleton homology reader normalizes the actual shifted
cohomology map, in the forward coefficient direction as well. -/
@[reassoc]
theorem singleHomologyShift_normalization (m a b : ℤ) (hab : m + a = b) (X : C) :
    homologyMap (((singleFunctors C).shiftIso m a b hab).inv.app X) a ≫
      ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).hom.app
        ((singleFunctor C b).obj X) ≫
      (singleObjHomologySelfIso (.up ℤ) b X).hom =
      (singleObjHomologySelfIso (.up ℤ) a X).hom := by
  apply (cancel_epi (singleObjHomologySelfIso (.up ℤ) a X).inv).1
  simp only [Category.assoc, singleHomologyInverse_shift_assoc,
    Iso.inv_hom_id]

end CochainComplex
