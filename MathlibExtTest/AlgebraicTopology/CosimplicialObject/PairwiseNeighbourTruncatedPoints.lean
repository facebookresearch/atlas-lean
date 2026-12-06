/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourTruncatedPoints
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
The two independent nilpotents in the iterated dual numbers over `ZMod 2` give a based
pairwise-neighbour tuple that occurs at order two but not at order one. A single nonzero
axis coordinate gives a point at order one, and its order-two readback is unchanged.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped BigOperators Simplicial

namespace PairwiseNeighbourTruncatedPointsTest

private abbrev F := ZMod 2
private abbrev Inner := DualNumber F
private abbrev A := DualNumber Inner
private abbrev inner : A := TrivSqZeroExt.inl (DualNumber.eps : Inner)
private abbrev outer : A := DualNumber.eps
private abbrev triangle : Fin 3 → Fin 1 → A := fun v _ ↦ ![0, inner, outer] v

private theorem inner_sq : inner * inner = 0 := by
  apply TrivSqZeroExt.ext <;> simp

private theorem inner_ne : inner ≠ 0 := by
  intro h
  simpa using congrArg (fun x : A ↦ x.fst.snd) h

private theorem mixed_ne : inner * outer ≠ 0 := by
  intro h
  simpa using congrArg (fun x : A ↦ x.snd.snd) h

private theorem triangle_based : IsBasedPairwise triangle := by
  refine isBasedPairwise_iff.mpr ⟨by simp, ?_, ?_⟩
  · intro b i j
    fin_cases b <;> simp [inner_sq]
  · intro b c h i j
    have hb : b = 0 := by omega
    have hc : c = 1 := by omega
    subst b
    subst c
    change inner * outer + inner * outer = 0
    rw [← two_mul, show (2 : A) = 0 from rfl, zero_mul]

private theorem triangle_orderTwo : DisplacementProductsVanish 2 triangle := by
  intro a
  have h := congrArg (lift (R := F) triangle_based) (prod_coords_eq_zero F 2 (Fin 1) a)
  simpa only [map_prod, lift_coord, map_zero] using h

private def trianglePoint : TruncatedCoordinateRing F (Fin 1) 2 ⦋2⦌ →ₐ[F] A :=
  liftTruncated F 2 triangle_based triangle_orderTwo

example : trianglePoint (truncation F (Fin 1) 2 ⦋2⦌ (coord F (0 : Fin 2) 0)) = inner :=
  liftTruncated_vertex F 2 triangle_based triangle_orderTwo 1 0

example : trianglePoint (truncation F (Fin 1) 2 ⦋2⦌ (coord F (1 : Fin 2) 0)) = outer :=
  liftTruncated_vertex F 2 triangle_based triangle_orderTwo 2 0

example : ¬ ∃ f : TruncatedCoordinateRing F (Fin 1) 1 ⦋2⦌ →ₐ[F] A,
    (truncatedPointsEquiv (ι := Fin 1) (A := A) F 1 ⦋2⦌ f).val = triangle := by
  rintro ⟨f, hf⟩
  have h := (truncatedPointsEquiv (ι := Fin 1) (A := A) F 1 ⦋2⦌ f).property.2
  rw [hf] at h
  let labels : Fin 2 → Fin 2 × Fin 1 := ![(0, 0), (1, 0)]
  have hh : (∏ t : Fin 2, triangle (labels t).1.succ (labels t).2) = 0 := h labels
  rw [Fin.prod_univ_two] at hh
  exact mixed_ne hh

private abbrev axis : Fin 3 → Fin 1 → A := fun v _ ↦ ![0, inner, 0] v

private theorem axis_based : IsBasedPairwise axis := by
  refine isBasedPairwise_iff.mpr ⟨by simp, ?_, ?_⟩
  · intro b i j
    fin_cases b <;> simp [inner_sq]
  · intro b c h i j
    have hb : b = 0 := by omega
    have hc : c = 1 := by omega
    subst b
    subst c
    simp

private theorem axis_orderOne : DisplacementProductsVanish 1 axis := by
  intro labels
  rw [Fin.prod_univ_two]
  have all (left right : Fin 2) : axis left.succ 0 * axis right.succ 0 = 0 := by
    fin_cases left <;> fin_cases right <;> simp [axis, inner_sq]
  exact all (labels 0).1 (labels 1).1

private def axisPoint : TruncatedCoordinateRing F (Fin 1) 1 ⦋2⦌ →ₐ[F] A :=
  (truncatedPointsEquiv F 1 ⦋2⦌).symm ⟨axis, axis_based, axis_orderOne⟩

example : axisPoint (truncation F (Fin 1) 1 ⦋2⦌ (coord F (0 : Fin 2) 0)) = inner :=
  liftTruncated_vertex F 1 axis_based axis_orderOne 1 0

example : axisPoint (truncation F (Fin 1) 1 ⦋2⦌ (coord F (1 : Fin 2) 0)) = 0 :=
  liftTruncated_vertex F 1 axis_based axis_orderOne 2 0

example : (truncatedPointsEquiv F 2 ⦋2⦌
      (axisPoint.comp (orderTransition F (Fin 1) (by decide : 1 ≤ 2) ⦋2⦌))).val = axis := by
  rw [truncatedPointsEquiv_comp_orderTransition, axisPoint, Equiv.apply_symm_apply]

example : (truncatedPointsEquiv F 1 ⦋1⦌
      (axisPoint.comp (truncatedReindex F 1 (SimplexCategory.δ 0)))).val 1 0 = -inner := by
  rw [truncatedPointsEquiv_comp_reindex, axisPoint, Equiv.apply_symm_apply]
  change (0 : A) - inner = -inner
  exact zero_sub _

end PairwiseNeighbourTruncatedPointsTest
