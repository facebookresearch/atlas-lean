/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Vertex images of wide pullbacks of higher tuples

A base tuple lifts through the native tuple wide pullback precisely when it lifts
in every factor. For a chosen factor tuple, apply this condition to its base value;
only the other factors need to be checked. The base value is retained at empty index.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits

variable {I : Type} (k n : ℕ) {P A : CommRingObjCat (Type 0)}
  {R : I → CommRingObjCat (Type 0)}
  (f : ∀ i, R i ⟶ A) (b : P ⟶ A) (p : ∀ i, P ⟶ R i)
  (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))

include h in
/-- The range of the native base map on tuples is the intersection of the ranges
of the original factor maps on tuples. These are ranges of infinitesimal maps,
not of the underlying ring maps. -/
theorem range_widePullbackRing_base :
    Set.range (map k n b) = ⋂ i, Set.range (map k n (f i)) := by
  classical
  let c := limit.cone (WidePullbackShape.wideCospan
    (higherInfinitesimalsTuple A.X k n) (fun i ↦ higherInfinitesimalsTuple (R i).X k n)
    (fun i ↦ map k n (f i)))
  let hc : IsLimit c := limit.isLimit _
  let e := widePullbackRingIso k n f b p hw h c hc
  ext y
  simp only [Set.mem_iInter, Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩ i
    have hi : map k n (p i) ≫ map k n (f i) = map k n b :=
      (map_comp k n (p i) (f i)).symm.trans
        (congrArg (map k n) (CommRingObjCat.hom_ext (hw i)))
    exact ⟨map k n (p i) x,
      congrArg (fun g : higherInfinitesimalsTuple P.X k n ⟶
        higherInfinitesimalsTuple A.X k n ↦ g x) hi⟩
  · intro hy
    choose x hx using hy
    let base : PUnit ⟶ higherInfinitesimalsTuple A.X k n := ↾fun _ ↦ y
    let legs (i : I) : PUnit ⟶ higherInfinitesimalsTuple (R i).X k n := ↾fun _ ↦ x i
    have w (i : I) : legs i ≫ map k n (f i) = base :=
      ConcreteCategory.ext_apply (fun _ ↦ hx i)
    let z : PUnit ⟶ higherInfinitesimalsTuple P.X k n :=
      WidePullbackCone.IsLimit.lift hc base legs w ≫ e.inv
    have hb : z ≫ map k n b = base := by
      have he : e.inv ≫ map k n b = WidePullbackCone.base c :=
        widePullbackRingIso_inv_base k n f b p hw h c hc
      change (WidePullbackCone.IsLimit.lift hc base legs w ≫ e.inv) ≫ map k n b = base
      rw [Category.assoc, he]
      exact WidePullbackCone.IsLimit.lift_base hc base legs w
    exact ⟨z PUnit.unit, ConcreteCategory.congr_hom hb PUnit.unit⟩

include h in
/-- A tuple in the selected factor lifts precisely when its base value has a
preimage in each of the other factors. The selected factor supplies its own lift. -/
theorem mem_range_widePullbackRing_factor_iff (j : I)
    (y : higherInfinitesimalsTuple (R j).X k n) :
    y ∈ Set.range (map k n (p j)) ↔
      ∀ i, i ≠ j → map k n (f j) y ∈ Set.range (map k n (f i)) := by
  classical
  let c := limit.cone (WidePullbackShape.wideCospan
    (higherInfinitesimalsTuple A.X k n) (fun i ↦ higherInfinitesimalsTuple (R i).X k n)
    (fun i ↦ map k n (f i)))
  let hc : IsLimit c := limit.isLimit _
  let e := widePullbackRingIso k n f b p hw h c hc
  constructor
  · rintro ⟨z, rfl⟩ i _
    have hi : map k n (p i) ≫ map k n (f i) = map k n b :=
      (map_comp k n (p i) (f i)).symm.trans
        (congrArg (map k n) (CommRingObjCat.hom_ext (hw i)))
    have hj : map k n (p j) ≫ map k n (f j) = map k n b :=
      (map_comp k n (p j) (f j)).symm.trans
        (congrArg (map k n) (CommRingObjCat.hom_ext (hw j)))
    exact ⟨map k n (p i) z,
      congrArg (fun g : higherInfinitesimalsTuple P.X k n ⟶
        higherInfinitesimalsTuple A.X k n ↦ g z) (hi.trans hj.symm)⟩
  · intro hy
    have exists_leg (i : I) : ∃ x : higherInfinitesimalsTuple (R i).X k n,
        map k n (f i) x = map k n (f j) y ∧ ∀ hij : i = j, hij ▸ x = y := by
      by_cases hi : i = j
      · subst i
        exact ⟨y, rfl, fun _ ↦ rfl⟩
      · obtain ⟨x, hx⟩ := hy i hi
        exact ⟨x, hx, fun hij ↦ (hi hij).elim⟩
    choose x hx using exists_leg
    let base : PUnit ⟶ higherInfinitesimalsTuple A.X k n := ↾fun _ ↦ map k n (f j) y
    let legs (i : I) : PUnit ⟶ higherInfinitesimalsTuple (R i).X k n := ↾fun _ ↦ x i
    have w (i : I) : legs i ≫ map k n (f i) = base :=
      ConcreteCategory.ext_apply (fun _ ↦ (hx i).1)
    let z : PUnit ⟶ higherInfinitesimalsTuple P.X k n :=
      WidePullbackCone.IsLimit.lift hc base legs w ≫ e.inv
    have hj : z ≫ map k n (p j) = legs j := by
      have he : e.inv ≫ map k n (p j) = WidePullbackCone.π c j :=
        widePullbackRingIso_inv_π k n f b p hw h c hc j
      change (WidePullbackCone.IsLimit.lift hc base legs w ≫ e.inv) ≫ map k n (p j) = legs j
      rw [Category.assoc, he]
      exact WidePullbackCone.IsLimit.lift_π hc base legs w j
    exact ⟨z PUnit.unit,
      (ConcreteCategory.congr_hom hj PUnit.unit).trans ((hx j).2 rfl)⟩

end CategoryTheory.higherInfinitesimalsTuple
