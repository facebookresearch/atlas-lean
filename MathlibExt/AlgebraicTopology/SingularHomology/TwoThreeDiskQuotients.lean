/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskSubspaces
import Mathlib.Tactic

/-! # Collapsing the base and selected disk cells -/

public noncomputable section
open Function Set Metric Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DiskFamily DiskFamily.Glued
namespace TwoThreeDisks

@[expose]
def pin {X : Type*} (A : Set X) : Setoid X where
  r x y := x = y ∨ x ∈ A ∧ y ∈ A
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr e.symm),
    fun h k ↦ by
      rcases h with rfl | ⟨hx, hy⟩
      · exact k
      · rcases k with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩⟩

def pinTrivial {X : Type*} [TopologicalSpace X] {A : Set X} (h : A.Subsingleton) :
    Quotient (pin A) ≃ₜ X where
  toFun := Quotient.lift id (fun _ _ u ↦ u.elim id (fun e ↦ h e.1 e.2))
  invFun := Quotient.mk _
  left_inv x := Quotient.inductionOn x (fun _ ↦ rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_id.quotient_lift _
  continuous_invFun := continuous_quotient_mk'

namespace Attaching
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "B" => ball (0 : V) 1
variable (a : Attaching) (t : Selection)
local notation "Full" => Glued (a.family Selection.both)

@[expose]
def pointFamily (_ : t.Slot) : C(S, Unit) := .const _ ()

private def rest {t : Selection} (j : Selection.both.Slot) (h : ¬ t.keep j.val = true) :
    t.complement.Slot :=
  ⟨j.val, by rw [Selection.complement_keep]; simpa using h⟩

private def projFun : Full → Glued (pointFamily t.complement)
  | .base _ => .base ()
  | .inside j z => if h : t.keep j.val then .base () else .inside (rest j h) z

private lemma projFun_param (j : Selection.both.Slot) (z : D) :
    a.projFun t (param (a.family .both) j z) = if h : t.keep j.val then .base ()
      else param (pointFamily t.complement) (rest j h) z := by
  rcases param_cases (a.family .both) j z with ⟨u, rfl⟩ | ⟨u, hu, he⟩
  · rw [param_boundary]; split_ifs <;> first | rfl | exact (param_boundary _ _ _).symm
  · have ez : z = ⟨u.val, ball_subset_closedBall u.prop⟩ := Subtype.ext hu.symm
    rw [he, ez]; simp only [param_inside]; rfl

def projectOnto : C(Full, Glued (pointFamily t.complement)) := ⟨a.projFun t,
  (Glued.continuous_iff _ _).mpr ⟨continuous_const, fun j ↦ by
    by_cases h : t.keep j.val = true
    · change Continuous (fun z ↦ a.projFun t (param (a.family .both) j z))
      simpa only [projFun_param, dite_eq_left h] using
        (continuous_const : Continuous (fun _ : D ↦ (base () : Glued (pointFamily t.complement))))
    · change Continuous (fun z ↦ a.projFun t (param (a.family .both) j z))
      simpa only [projFun_param, dite_eq_right h] using
        continuous_param (pointFamily t.complement) (rest j h)⟩⟩

private lemma killed (x : Full) (hx : x ∈ range (a.inclusion t)) : a.projectOnto t x = base () := by
  cases x with
  | base y => rfl
  | inside j z =>
    change (if h : t.keep j.val then _ else _) = _
    rw [dite_eq_left ((a.range_inside t j z).mp hx)]

private def quotientTo :
    C(Quotient (pin (range (a.inclusion t))), Glued (pointFamily t.complement)) :=
  ⟨Quotient.lift (a.projectOnto t) (fun x y e ↦ e.elim (congrArg _) (fun h ↦
    (a.killed t x h.1).trans (a.killed t y h.2).symm)),
    (a.projectOnto t).continuous.quotient_lift _⟩

def vertex : S := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

private def quotientFrom :
    C(Glued (pointFamily t.complement), Quotient (pin (range (a.inclusion t)))) := by
  let q := Quotient.mk (pin (range (a.inclusion t)))
  let g : C(Unit, Quotient (pin (range (a.inclusion t)))) := .const _ (q (base vertex))
  let d (j : t.complement.Slot) : C(D, Quotient (pin (range (a.inclusion t)))) :=
    ⟨fun z ↦ q (param (a.family .both) (allSlot j.val) z),
      continuous_quotient_mk'.comp (continuous_param ..)⟩
  exact desc _ g d (fun j u ↦ by
    change q (param _ _ (boundary u)) = q (base vertex); rw [param_boundary]; apply Quotient.sound
    exact Or.inr ⟨range_base .., range_base ..⟩)

private lemma from_base : a.quotientFrom t (base ()) = Quotient.mk _ (base vertex) := desc_base ..
private lemma from_param (j : t.complement.Slot) (z : D) :
    a.quotientFrom t (param _ j z) = Quotient.mk _ (param (a.family .both) (allSlot j.val) z) :=
  desc_param ..

private lemma opposite (j : t.complement.Slot) : ¬ t.keep j.val = true := by
  have h := j.prop; rw [Selection.complement_keep] at h; simpa using h

/-- **Collapsing the circle and selected disks retains just the other disks at a point.**

In the circle complex with a degree-two disk and a degree-three disk, take the subspace
consisting of the full circle and either, neither or both attached disks. Its point-collapse
quotient is homeomorphic to the space formed by attaching each remaining closed disk
to a single point by the constant boundary map, by the homeomorphism induced by the map
that sends the circle and the selected disks to the point and each point of a remaining disk
to the same point of its copy attached at the point.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
def quotientHomeo : Quotient (pin (range (a.inclusion t))) ≃ₜ Glued (pointFamily t.complement) where
  toFun := a.quotientTo t
  invFun := a.quotientFrom t
  continuous_toFun := (a.quotientTo t).continuous
  continuous_invFun := (a.quotientFrom t).continuous
  left_inv x := by
    induction x using Quotient.inductionOn with | _ x =>
      rcases Glued.reps (a.family .both) x with ⟨y, rfl⟩ | ⟨j, z, rfl⟩
      · change a.quotientFrom t (base ()) = _; rw [from_base]; apply Quotient.sound
        exact Or.inr ⟨range_base .., range_base ..⟩
      · change a.quotientFrom t (a.projFun t (param _ j z)) = _
        rw [projFun_param]; split_ifs with h
        · rw [from_base]; apply Quotient.sound; refine Or.inr ⟨range_base .., ?_⟩
          exact ⟨param (a.family t) ⟨j.val, h⟩ z, inclusion_param ..⟩
        · exact from_param ..
  right_inv x := by
    rcases Glued.reps (pointFamily t.complement) x with ⟨⟨⟩, rfl⟩ | ⟨j, z, rfl⟩
    · rw [from_base]; rfl
    · rw [from_param]; change a.projFun t (param _ _ _) = _
      have hj : ¬ t.keep (allSlot j.val).val = true := opposite t j
      rw [projFun_param, dite_eq_right hj]; rfl

lemma quotientHomeo_mk (x : Full) :
    a.quotientHomeo t (Quotient.mk _ x) = a.projectOnto t x := by rfl

lemma project_base (y : S) : a.projectOnto t (base y) = base () := by rfl
lemma project_kept (j : Selection.both.Slot) (hj : t.keep j.val = true) (z : D) :
    a.projectOnto t (param _ j z) = base () := by
  change a.projFun t _ = _; rw [projFun_param, dite_eq_left hj]
lemma project_remains (j : t.complement.Slot) (z : D) : a.projectOnto t
    (param (a.family .both) (allSlot j.val) z) = param (pointFamily t.complement) j z := by
  have hj : ¬ t.keep (allSlot j.val).val = true := opposite t j
  change a.projFun t _ = _
  rw [projFun_param, dite_eq_right hj]; rfl

end Attaching
end TwoThreeDisks
