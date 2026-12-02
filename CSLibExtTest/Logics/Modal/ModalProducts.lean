/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ModalProducts

namespace ModalProductsTest

open ModalProducts

private def R (_ : Bool) (x y : Bool) : Prop := x = false ∧ y = true
private def x : Bool → Bool := fun _ ↦ false
private def y : Bool → Bool := fun k ↦ k
private def z : Bool → Bool := fun _ ↦ true

private theorem x_to_y : step R true x y := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro k hk
  cases k <;> simp_all [x, y]

private theorem y_to_z : step R false y z := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro k hk
  cases k <;> simp_all [y, z]

-- The selected coordinate changes; a single step cannot change both.
example : ¬ step R true x z := fun h ↦ Bool.noConfusion (h.2 false (by decide))

example : ∃ t, step R false x t ∧ step R true t z :=
  step_commute R (by decide) x_to_y y_to_z

open Cslib.Logic.Modal (Model Satisfies)
open scoped Cslib.Logic

-- Check the accessibility relation of the constructed CSLib frame, not just `step`.
example : (frame R).diagonal true x y := x_to_y

example : ¬ (frame R).diagonal true x z :=
  fun h ↦ Bool.noConfusion (h.2 false (by decide))

example : embed false (Cslib.Modal.Formula.box (.atom ())) =
    (d[false](.atom ()) : Formula Bool Unit) := rfl

example : substitute (fun _ ↦ .false) (d[false](.atom ()) : Formula Bool Unit) =
    (d[false].false : Formula Bool Unit) := rfl

example : ¬ factorValid (⟨()⟩ : Nonempty Unit) (fun _ _ ↦ False) (.atom ()) := by
  intro h
  exact h (fun _ _ ↦ False) ()

example : ¬ factorValid (⟨()⟩ : Nonempty Unit) (fun _ _ ↦ False)
    (Cslib.Modal.Formula.neg (.atom ())) := by
  intro h
  exact h (fun _ _ ↦ True) () trivial

private theorem diamond_step {W : Bool → Type} {r : (i : Bool) → W i → W i → Prop}
    (M : Model ((i : Bool) → W i) (PFunctor.linear.{0, 0} Bool) Unit)
    (hM : M.toFrame = frame r) (i : Bool) (p : Formula Bool Unit) (x : (i : Bool) → W i) :
    Satisfies M x (d⟨i⟩p) ↔ ∃ y, step r i x y ∧ Satisfies M y p := by
  have h : Satisfies M x (d⟨i⟩p) ↔ ∃ y, M.toFrame.diagonal i x y ∧ Satisfies M y p :=
    Satisfies.dynDiamond_iff_exists
  rw [hM] at h
  exact h

private theorem box_step {W : Bool → Type} {r : (i : Bool) → W i → W i → Prop}
    (M : Model ((i : Bool) → W i) (PFunctor.linear.{0, 0} Bool) Unit)
    (hM : M.toFrame = frame r) (i : Bool) (p : Formula Bool Unit) (x : (i : Bool) → W i) :
    Satisfies M x (d[i]p) ↔ ∀ y, step r i x y → Satisfies M y p := by
  have h : Satisfies M x (d[i]p) ↔ ∀ y, M.toFrame.diagonal i x y → Satisfies M y p :=
    Satisfies.dynBox_iff_forall
  rw [hM] at h
  exact h

-- The actual modal formula is valid under every valuation on each product frame.
example (L : Bool → Set (Cslib.Modal.Formula Unit)) (p : Formula Bool Unit)
    (i j : Bool) (hij : i ≠ j) : commutation i j p ∈ productLogic.{0, 0, 0} L := by
  intro W _ r _ M hM x
  have hiff : Satisfies M x ((d⟨j⟩(d⟨i⟩p)).iff (d⟨i⟩(d⟨j⟩p))) ↔
      (Satisfies M x (d⟨j⟩(d⟨i⟩p)) ↔ Satisfies M x (d⟨i⟩(d⟨j⟩p))) :=
    Satisfies.iff_iff_iff
  apply hiff.mpr
  constructor
  · intro h
    obtain ⟨y, hxy, hy⟩ := (diamond_step M hM j _ x).mp h
    obtain ⟨z, hyz, hz⟩ := (diamond_step M hM i _ y).mp hy
    obtain ⟨t, hxt, htz⟩ := step_commute r hij hxy hyz
    exact (diamond_step M hM i _ x).mpr ⟨t, hxt, (diamond_step M hM j _ t).mpr ⟨z, htz, hz⟩⟩
  · intro h
    obtain ⟨y, hxy, hy⟩ := (diamond_step M hM i _ x).mp h
    obtain ⟨z, hyz, hz⟩ := (diamond_step M hM j _ y).mp hy
    obtain ⟨t, hxt, htz⟩ := step_commute r hij.symm hxy hyz
    exact (diamond_step M hM j _ x).mpr ⟨t, hxt, (diamond_step M hM i _ t).mpr ⟨z, htz, hz⟩⟩

example (L : Bool → Set (Cslib.Modal.Formula Unit)) (p : Formula Bool Unit)
    (i j : Bool) (hij : i ≠ j) : churchRosser i j p ∈ productLogic.{0, 0, 0} L := by
  intro W _ r _ M hM x
  have himp : Satisfies M x ((d⟨i⟩(d[j]p)).imp (d[j](d⟨i⟩p))) ↔
      (Satisfies M x (d⟨i⟩(d[j]p)) → Satisfies M x (d[j](d⟨i⟩p))) :=
    Satisfies.imp_iff_imp
  apply himp.mpr
  intro h
  obtain ⟨z, hxz, hz⟩ := (diamond_step M hM i _ x).mp h
  apply (box_step M hM j _ x).mpr
  intro y hxy
  obtain ⟨t, hyt, hzt⟩ := step_churchRosser r hij hxy hxz
  exact (diamond_step M hM i _ y).mpr ⟨t, hyt, (box_step M hM j p z).mp hz t hzt⟩

-- Validity is not vacuous: a product of singleton frames witnesses failure of falsehood.
example : (.false : Formula Bool Unit) ∉ productLogic.{0, 0, 0} (fun _ ↦ ∅) := by
  intro h
  let r : Bool → Unit → Unit → Prop := fun _ _ _ ↦ False
  let M : Model (Bool → Unit) (PFunctor.linear.{0, 0} Bool) Unit := ⟨frame r, fun _ _ ↦ False⟩
  exact h (fun _ ↦ Unit) (fun _ ↦ ⟨()⟩) r (by simp) M rfl (fun _ ↦ ())

example : ¬ IsNormal (∅ : Set (Formula Bool Unit)) := by
  intro h
  exact h.1 (.not .false) (fun _ _ _ _ _ ↦ id)

example (L : Bool → Set (Cslib.Modal.Formula Unit)) (p : Formula Bool Unit) :
    churchRosser false true p ∈ commutator L := by
  intro S _ _ h
  exact (h false true (by decide) p).2

end ModalProductsTest
