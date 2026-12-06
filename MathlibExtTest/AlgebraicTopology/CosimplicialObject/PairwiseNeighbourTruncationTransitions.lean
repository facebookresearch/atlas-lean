/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourTruncationTransitions
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
In characteristic two, independent square-zero directions give a nonzero mixed product
in order two. Along the order transitions this product dies at order one, a single
coordinate dies only at order zero, and the scalar `1` survives. The face dropping
vertex zero rebases a surviving order-one coordinate to the difference of two coordinates.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourTruncationTransitionsTest

private abbrev F := ZMod 2
private abbrev DoubleDual := DualNumber (DualNumber F)
private abbrev inner : DoubleDual := TrivSqZeroExt.inl (DualNumber.eps : DualNumber F)
private abbrev outer : DoubleDual := DualNumber.eps
private abbrev Q := CoordinateRing F 2 (Fin 1)

private def triangle : Fin 3 → Fin 1 → DoubleDual := fun v _ ↦ ![0, inner, outer] v

private theorem triangle_isBased : IsBasedPairwise triangle := by
  refine isBasedPairwise_iff.mpr ⟨by simp [triangle], ?_, ?_⟩
  · have hinner : inner * inner = 0 := by
      apply TrivSqZeroExt.ext <;> simp
    intro b i j
    fin_cases b <;> simp [triangle, hinner]
  · intro b c h i j
    have hb : b = 0 := by omega
    have hc : c = 1 := by omega
    subst b
    subst c
    change inner * outer + inner * outer = 0
    rw [← two_mul, show (2 : DoubleDual) = 0 from rfl, zero_mul]

private def x : Q := coord F (0 : Fin 2) (0 : Fin 1)
private def y : Q := coord F (1 : Fin 2) (0 : Fin 1)
private def q (order : ℕ) := truncation F (Fin 1) order ⦋2⦌
private def down21 := orderTransition F (Fin 1) (lower := 1) (upper := 2) (by decide) ⦋2⦌
private def down10 := orderTransition F (Fin 1) (lower := 0) (upper := 1) (by decide) ⦋2⦌

private def full : TruncatedCoordinateRing F (Fin 1) 2 ⦋2⦌ ≃ₐ[F] Q :=
  truncationEquivOfLenLE F (Fin 1) (by decide)

example : full.symm.toAlgHom = q 2 := truncationEquivOfLenLE_symm_toAlgHom F (Fin 1) _

example : q 2 (x * y) ≠ 0 := by
  intro hz
  have h : x * y = 0 := by
    have he := congrArg full hz
    rwa [show full (q 2 (x * y)) = x * y from truncationEquivOfLenLE_apply F (Fin 1) _ _,
      map_zero] at he
  have h' : inner * outer = 0 := by
    simpa [x, y, triangle] using congrArg (lift (R := F) triangle_isBased) h
  simpa using congrArg (fun z : DoubleDual ↦ z.snd.snd) h'

example : down21 (q 2 (x * y)) = 0 := by
  rw [show down21 (q 2 (x * y)) = q 1 (x * y) from orderTransition_apply F (Fin 1) _ _ _]
  have h : x * y ∈ RingHom.ker (augmentation F 2 (Fin 1)).toRingHom ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr (augmentation_coord F 2 (Fin 1) 0 0))
      (RingHom.mem_ker.mpr (augmentation_coord F 2 (Fin 1) 1 0))
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

private def axisReadout : Q →ₐ[F] DualNumber F :=
  lift (R := F) (p := fun v _ ↦ ![0, DualNumber.eps, 0] v) (by
    refine isBasedPairwise_iff.mpr ⟨by simp, ?_, ?_⟩
    · intro b i j
      fin_cases b <;> simp
    · intro b c h i j
      have hb : b = 0 := by omega
      have hc : c = 1 := by omega
      subst b
      subst c
      simp)

private theorem axisReadout_kills_square (z : Q)
    (hz : z ∈ RingHom.ker (augmentation F 2 (Fin 1)).toRingHom ^ 2) : axisReadout z = 0 := by
  let I := RingHom.ker (augmentation F 2 (Fin 1)).toRingHom
  have hmap : Ideal.map axisReadout.toRingHom I ≤
      Ideal.span ({DualNumber.eps} : Set (DualNumber F)) := by
    dsimp only [I]
    rw [ker_augmentation_eq_span, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨⟨b, i⟩, rfl⟩, rfl⟩
    fin_cases b
    · exact Ideal.subset_span
        (show axisReadout (coord F 0 i) = DualNumber.eps from lift_coord _ _ _)
    · exact (show axisReadout (coord F 1 i) = 0 from lift_coord _ _ _) ▸ Ideal.zero_mem _
  have hsq : Ideal.map axisReadout.toRingHom (I ^ 2) ≤ ⊥ := by
    rw [Ideal.map_pow]
    refine (Ideal.pow_right_mono hmap 2).trans ?_
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
    exact Ideal.span_le.mpr (by simp)
  exact Ideal.mem_bot.mp (hsq (Ideal.mem_map_of_mem _ hz))

example : down21 (q 2 x) ≠ 0 := by
  intro hz
  have hx : q 1 x = 0 := (orderTransition_apply F (Fin 1) _ _ x).symm.trans hz
  have he : axisReadout x = 0 := axisReadout_kills_square x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have heps : (DualNumber.eps : DualNumber F) = 0 := (lift_coord _ 0 0).symm.trans he
  simpa using congrArg TrivSqZeroExt.snd heps

example : down10 (down21 (q 2 x)) = 0 := by
  rw [show down21 (q 2 x) = q 1 x from orderTransition_apply F (Fin 1) _ _ _,
    show down10 (q 1 x) = q 0 x from orderTransition_apply F (Fin 1) _ _ _]
  have hx : x ∈ RingHom.ker (augmentation F 2 (Fin 1)).toRingHom ^ 1 := by
    rw [Submodule.pow_one]
    exact RingHom.mem_ker.mpr (augmentation_coord F 2 (Fin 1) 0 0)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

private def scalarReadout : TruncatedCoordinateRing F (Fin 1) 0 ⦋2⦌ →ₐ[F] F :=
  Ideal.Quotient.liftₐ _ (augmentation F 2 (Fin 1)) (by
    intro z hz
    have h : z ∈ RingHom.ker (augmentation F 2 (Fin 1)).toRingHom ^ 1 := hz
    rw [Submodule.pow_one] at h
    exact RingHom.mem_ker.mp h)

example : scalarReadout (down10 (down21 (q 2 (algebraMap F Q 1)))) = 1 := by
  simp

private abbrev dropZero : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 0

example : down21 (truncatedReindex F 2 dropZero
      (truncation F (Fin 1) 2 ⦋1⦌ (coord F (0 : Fin 1) (0 : Fin 1)))) = q 1 y - q 1 x := by
  let point (order : ℕ) := truncation F (Fin 1) order ⦋1⦌ (coord F (0 : Fin 1) (0 : Fin 1))
  let downEdge := orderTransition F (Fin 1) (lower := 1) (upper := 2) (by decide) ⦋1⦌
  have square : down21 (truncatedReindex F 2 dropZero (point 2)) =
      truncatedReindex F 1 dropZero (downEdge (point 2)) :=
    AlgHom.congr_fun (orderTransition_naturality F (Fin 1)
      (lower := 1) (upper := 2) (by decide) dropZero) (point 2)
  have hpoint : downEdge (point 2) = point 1 := orderTransition_apply F (Fin 1) _ _ _
  rw [hpoint] at square
  exact square.trans (truncatedReindex_coord F 1 dropZero 0 0)

example : down10.comp down21 =
    orderTransition F (Fin 1) (lower := 0) (upper := 2) (by decide) ⦋2⦌ :=
  orderTransition_trans F (Fin 1) (middle := 1) (by decide) (by decide) _

example : orderTransitionNatTrans F (Fin 1) (le_refl 1) = 𝟙 _ :=
  orderTransitionNatTrans_refl F (Fin 1) 1

end PairwiseNeighbourTruncationTransitionsTest
