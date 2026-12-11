/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SuspensionPinch
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples

/-! # Tests of signed turns and of the order of the two halves in a suspension pinch -/

open Topology SuspensionPinch Set Function ContinuousMap CategoryTheory Limits
open scoped unitInterval
noncomputable section
namespace SuspensionPinchTest
private abbrev T := AddCircle (1 : ℝ)
private abbrev K : PointedTopCat := Under.mk (TopCat.ofHom (.const PUnit (0 : T)))
private abbrev X := suspension false
private abbrev pr : C(I × Bool, ReducedSuspension false) :=
  ⟨_, (ReducedSuspension.isQuotientMap_proj false).continuous⟩
private theorem hpr : IsQuotientMap pr := ReducedSuspension.isQuotientMap_proj false
private abbrev wrap : C(ℝ, T) := ⟨(↑), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
private theorem integer_zero (n : ℤ) : wrap n = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩
private def turns (n : ℤ) : C(I × Bool, T) :=
  ⟨fun z ↦ wrap (z.1.val * (if z.2 then (n : ℝ) else 0)),
  wrap.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
    ((continuous_of_discreteTopology : Continuous (fun b : Bool ↦ if b then (n : ℝ) else 0)).comp
      continuous_snd))⟩
private theorem atRim (n : ℤ) {z : I × Bool} (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = false) :
    turns n z = 0 := by
  rcases z with ⟨t, b⟩; rcases hz with e|e|e
  · change t = 0 at e; subst t; simp [turns, wrap]
  · change t = 1 at e; subst t
    cases b <;> simp [turns, wrap, show ((n : ℝ) : T) = 0 from integer_zero n]
  · change b = false at e; subst b; simp [turns, wrap]
private theorem factors (n : ℤ) : FactorsThrough (turns n) pr := by
  intro z w e; rcases (ReducedSuspension.proj_eq_iff false ..).mp e with rfl|⟨hz, hw⟩
  · rfl
  · exact (atRim n hz).trans (atRim n hw).symm
private def deg (n : ℤ) : X ⟶ K := Under.homMk (TopCat.ofHom (hpr.lift _ (factors n))) (by
  apply TopCat.ext; rintro ⟨⟩
  have h : pr (0, false) = ReducedSuspension.point false :=
    (ReducedSuspension.proj_eq_point_iff ..).mpr (.inl rfl)
  change hpr.lift _ (factors n) (ReducedSuspension.point false) = 0; rw [← h]
  exact (ContinuousMap.congr_fun (hpr.lift_comp _ (factors n)) (0, false)).trans
    (atRim n (.inl rfl)))
private theorem value (n : ℤ) (t : I) :
    (deg n).right (ReducedSuspension.proj false (t, true)) = wrap (t.val * n) := by
  have h := ContinuousMap.congr_fun (hpr.lift_comp _ (factors n)) (t, true)
  exact h.trans (by simp [turns])

-- Detect the whole signed loop, not merely the seam or an identity of formal morphisms.
private def traced (n m : ℤ) : Path (0 : T) 0 :=
  let f := sum false (deg n) (deg m)
  let e := (PointedTopCat.map_basepoint f).symm
  (((ReducedSuspension.meridian false) true).map f.right.hom.continuous).cast e e
private def realLift (n m : ℤ) : C(I, ℝ) :=
  ⟨fun t ↦ min (2 * t.val) 1 * n + max (2 * t.val - 1) 0 * m, by fun_prop⟩
private theorem lifts (n m : ℤ) : wrap ∘ realLift n m = traced n m := by
  funext t
  change wrap (min (2 * t.val) 1 * n + max (2 * t.val - 1) 0 * m) =
    (sum false (deg n) (deg m)).right (ReducedSuspension.proj false (t, true))
  by_cases h : t.val ≤ 1 / 2
  · rw [sum_lower _ _ _ _ _ h, value, min_eq_left (by linarith), max_eq_right (by linarith)]; simp
  · rw [sum_upper _ _ _ _ _ (lt_of_not_ge h), value, min_eq_right (by linarith),
      max_eq_left (by linarith)]
    change ((1 * (n : ℝ) + (2 * t.val - 1) * m : ℝ) : T) = (( (2 * t.val - 1) * m : ℝ) : T)
    rw [one_mul, AddCircle.coe_add, show ((n : ℝ) : T) = 0 from integer_zero n, zero_add]

example (n m : ℤ) :
    (((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy (.mk (traced n m)) ⟨0, rfl⟩).val : ℝ) =
      n + m := by
  have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy_eq_apply_one (e := ⟨(0 : ℝ), rfl⟩)
    (lifts n m) (by norm_num [realLift])
  exact h.trans (by norm_num [realLift])

-- The order remains visible on representatives although additive functors forget it.
example : sum false (deg 1) (deg 2) ≠ sum false (deg 2) (deg 1) := by
  intro e; let t : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have h := ConcreteCategory.congr_hom (congrArg (fun f : X ⟶ K ↦ f.right) e)
    (ReducedSuspension.proj false (t, true))
  have ht : t.val ≤ 1 / 2 := by norm_num [t]
  rw [sum_lower _ _ _ _ _ ht, sum_lower _ _ _ _ _ ht, value, value] at h
  have eq : (((1 / 2 : ℝ) : T)) = 0 := by
    change wrap ((2 * (1 / 4 : ℝ)) * (1 : ℤ)) = wrap ((2 * (1 / 4 : ℝ)) * (2 : ℤ)) at h
    norm_num at h; exact h.trans (AddCircle.coe_period 1)
  have z := AddCircle.injOn_coe_Ico (1 : ℝ) 0 (x₁ := (1 / 2 : ℝ)) (x₂ := 0)
    (by norm_num) (by norm_num) eq
  norm_num at z

private abbrev P : ObjectProperty PointedTopCat.{0} := fun _ ↦ True

-- These unequal representatives give identical homomorphisms, in either variance.
example (F : PointedTopCat.{0} ⥤ AddCommGrpCat.{0}) (h0 : IsZero (F.obj one))
    (hW : IsColimit (BinaryCofan.mk (F.map (coprod.inl : X ⟶ X ⨿ X)) (F.map coprod.inr)))
    (hH : ∀ f g : X ⟶ X, f.right.hom.HomotopicRel g.right.hom {ReducedSuspension.point false} →
      F.map f = F.map g) :
    F.map (sum false (deg 1) (deg 2)) = F.map (sum false (deg 2) (deg 1)) := by
  have h (f g : X ⟶ K) : F.map (sum false f g) = F.map f + F.map g :=
    map_sum false P trivial trivial trivial trivial (P.ι ⋙ F) h0 hW hH f g
  rw [h, h, add_comm]

example (F : PointedTopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0}) (h0 : IsZero (F.obj (Opposite.op one)))
    (hW : IsLimit (BinaryFan.mk (F.map (coprod.inl : X ⟶ X ⨿ X).op) (F.map coprod.inr.op)))
    (hH : ∀ f g : X ⟶ X, f.right.hom.HomotopicRel g.right.hom {ReducedSuspension.point false} →
      F.map f.op = F.map g.op) :
    F.map (sum false (deg 1) (deg 2)).op = F.map (sum false (deg 2) (deg 1)).op := by
  have h (f g : X ⟶ K) : F.map (sum false f g).op = F.map f.op + F.map g.op :=
    comap_sum false P trivial trivial trivial trivial (P.ι.op ⋙ F) h0 hW hH f g
  rw [h, h, add_comm]

end SuspensionPinchTest
