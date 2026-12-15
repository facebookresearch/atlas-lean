/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionSplitJoint
public import MathlibExt.Probability.Process.PoissonCellDrivers
public import MathlibExt.Probability.Process.ReactionFrozenPathForm
public import MathlibExt.Probability.Process.ReactionOneEventCell

/-! # Agreement of both endpoints on a shared one-event cell -/

@[expose] public section

open Set
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonProcess

-- The states reachable from `x` before a second count give a local rate bound.
def RatesBoundAtNeighbours {ι E : Type*} [AddCommMonoid E]
    (r : ι → E → ℝ≥0) (ζ : ι → E) (x : E) (M : ℝ≥0) : Prop :=
  ∀ i, r i x ≤ M ∧ ∀ j, r i (x + ζ j) ≤ M

lemma frozenSplit_counts_left {d R : ℕ} (x z : Fin d → ℤ) (ζ : Fin R → Fin d → ℤ)
    (C : Fin 3 × Fin R → ℕ) :
    jointLeft (jointState x z + ∑ i, C i • jointSplitJump ζ i) =
      x + ∑ k, (C (0, k) + C (1, k)) • ζ k := by
  funext j
  change (jointState x z + ∑ i, C i • jointSplitJump ζ i) (Fin.castAdd d j) = _
  simp only [Pi.add_apply, Fin.addCases_left, jointState, Finset.sum_apply]
  congr 1
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_three]
  simp only [jointSplitJump, jointState, Pi.smul_apply, Fin.addCases_left]
  norm_num [add_nsmul, add_mul]

lemma frozenSplit_counts_right {d R : ℕ} (x z : Fin d → ℤ) (ζ : Fin R → Fin d → ℤ)
    (C : Fin 3 × Fin R → ℕ) :
    jointRight (jointState x z + ∑ i, C i • jointSplitJump ζ i) =
      z + ∑ k, (C (0, k) + C (2, k)) • ζ k := by
  funext j
  change (jointState x z + ∑ i, C i • jointSplitJump ζ i) (Fin.natAdd d j) = _
  simp only [Pi.add_apply, Fin.addCases_right, jointState, Finset.sum_apply]
  congr 1
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_three]
  simp only [jointSplitJump, jointState, Pi.smul_apply, Fin.addCases_right]
  norm_num [add_nsmul, add_mul]

lemma jointState_integerVector {d : ℕ} (x z : Fin d → ℤ) :
    integerVector (d + d) (jointState x z) =
      jointState (integerVector d x) (integerVector d z) := by
  funext j
  induction j using Fin.addCases with
  | left j => simp only [integerVector, jointState, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Fin.addCases_left]
  | right j => simp only [integerVector, jointState, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Fin.addCases_right]

lemma jointLeft_integerVector {d : ℕ} (x : Fin (d + d) → ℤ) :
    jointLeft (integerVector (d + d) x) = integerVector d (jointLeft x) := rfl

lemma jointRight_integerVector {d : ℕ} (x : Fin (d + d) → ℤ) :
    jointRight (integerVector (d + d) x) = integerVector d (jointRight x) := rfl

-- A bounded one-event cell agrees at both endpoints. Given one split block and its spliced common
-- block, assume all starting and one-jump-neighbour rates are bounded by `M`, and that at most
-- one split count falls in its operational envelope. The split path and the two separately
-- decoded local paths then agree at the right endpoint, and each path is constant or one step.
--
-- Source: derived here by freezing each one-event path and matching the resulting terminal
-- counts.
theorem match_oneEvent_cell {d R : ℕ} (x z : Fin d → ℤ) (ζ : Fin R → Fin d → ℤ)
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (T M : ℝ≥0)
    (w : Fin 3 × Fin R → ℝ≥0 → ℕ) (U : ℝ≥0 → Fin (d + d) → ℝ)
    (hm : ∀ i, Monotone (w i)) (hr : ∀ i, IsRightContinuous (w i)) (h0 : ∀ i, w i 0 = 0)
    (hbudget : ∑ i, w i (M * T) ≤ 1)
    (hMx : RatesBoundAtNeighbours (fun i a ↦ r i (integerVector d a)) ζ x M)
    (hMz : RatesBoundAtNeighbours (fun i a ↦ r' i (integerVector d a)) ζ z M)
    (hMS : RatesBoundAtNeighbours
      (fun i a ↦ jointSplitRate r r' i (integerVector (d + d) a)) (jointSplitJump ζ)
      (jointState x z) M) (hU : IsRightContinuous U)
    (hE : ∀ t ∈ Icc 0 T, U t = integerVector (d + d) (jointState x z) +
      ∑ i, w i (intensityClock (jointSplitRate r r' i ∘ U) 0 t) •
        integerVector (d + d) (jointSplitJump ζ i)) :
    let c := commonCellDrivers (fun k ↦ r k (integerVector d x))
      (fun k ↦ r' k (integerVector d z)) T w
    let L (t : ℝ≥0) := integerVector d (decodeReactionState r ζ t (x, c))
    let R' (t : ℝ≥0) := integerVector d (decodeReactionState r' ζ t (z, c))
    L T = jointLeft (U T) ∧ R' T = jointRight (U T) ∧ HasAtMostOneStep 0 T U ∧
      HasAtMostOneStep 0 T L ∧ HasAtMostOneStep 0 T R' := by
  intro c L R'
  let a (k : Fin R) := r k (integerVector d x)
  let b (k : Fin R) := r' k (integerVector d z)
  let J := jointState x z
  let S (i : Fin 3 × Fin R) := jointSplitRate r r' i (integerVector (d + d) J)
  let side (k : Fin R) : Fin 3 := if b k ≤ a k then 1 else 2
  have hread (k : Fin R) : c k = appendCount (min (a k) (b k) * T) (w (0, k), w (side k, k)) := rfl
  have hmC (k : Fin R) : Monotone (c k) := by
    rw [hread]
    exact monotone_appendCount _ (hm _) (hm _) (h0 _)
  have hRC (k : Fin R) : IsRightContinuous (c k) := by
    rw [hread]
    exact rightContinuous_appendCount _ (hr _) (hr _) (h0 _)
  have hzero (k : Fin R) : c k 0 = 0 := by rw [hread]; exact appendCount_zero _ (h0 _)
  have hcap : ∑ k, c k (M * T) ≤ 1 :=
    (commonCellDrivers_sum_le a b T (M * T) w hm (fun k ↦ mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (hMx k).1) zero_le)).trans hbudget
  have hL (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      L t = integerVector d (x + ∑ i, c i (a i * t) • ζ i) :=
    congrArg (integerVector d) (decodeReactionState_eq_frozen_of_oneEvent c r ζ x T M
      hmC hRC hzero hcap hMx ht.2)
  have hR' (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      R' t = integerVector d (z + ∑ i, c i (b i * t) • ζ i) :=
    congrArg (integerVector d) (decodeReactionState_eq_frozen_of_oneEvent c r' ζ z T M
      hmC hRC hzero hcap hMz ht.2)
  have hS := reaction_eq_frozen_of_oneEvent w (jointSplitRate r r') (jointSplitJump ζ)
    J T M U hm hr h0 hbudget hMS hU hE
  have he (k : Fin R) : S (0, k) = min (a k) (b k) ∧
      S (1, k) = a k - min (a k) (b k) ∧ S (2, k) = b k - min (a k) (b k) := by
    simp [S, J, jointState_integerVector, jointSplitRate, splitRate, a, b]
  have ht : T ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, le_rfl⟩
  have hSL (k : Fin R) : c k (a k * T) = w (0, k) (S (0, k) * T) + w (1, k) (S (1, k) * T) := by
    rw [(he k).1, (he k).2.1]
    exact (commonCellDrivers_frozen_counts a b T w h0 k).1
  have hSR (k : Fin R) : c k (b k * T) = w (0, k) (S (0, k) * T) + w (2, k) (S (2, k) * T) := by
    rw [(he k).1, (he k).2.2]
    exact (commonCellDrivers_frozen_counts a b T w h0 k).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL T ht, hS ht, jointLeft_integerVector, frozenSplit_counts_left]
    simp only [hSL, S]
  · rw [hR' T ht, hS ht, jointRight_integerVector, frozenSplit_counts_right]
    simp only [hSR, S]
  · exact ((frozenPath_hasAtMostOneStep w S (jointSplitJump ζ) J T hm hr h0
      ((Finset.sum_le_sum fun i _ ↦ hm i
        (mul_le_mul_of_nonneg_right (hMS i).1 zero_le)).trans hbudget)).comp
      (integerVector (d + d))).congr zero_le hS.symm
  · exact ((frozenPath_hasAtMostOneStep c a ζ x T hmC hRC hzero
      ((Finset.sum_le_sum fun i _ ↦ hmC i
        (mul_le_mul_of_nonneg_right (hMx i).1 zero_le)).trans hcap)).comp
      (integerVector d)).congr zero_le (fun _ hu ↦ (hL _ hu).symm)
  · exact ((frozenPath_hasAtMostOneStep c b ζ z T hmC hRC hzero
      ((Finset.sum_le_sum fun i _ ↦ hmC i
        (mul_le_mul_of_nonneg_right (hMz i).1 zero_le)).trans hcap)).comp
      (integerVector d)).congr zero_le (fun _ hu ↦ (hR' _ hu).symm)

end ProbabilityTheory.ReactionTimeChange
