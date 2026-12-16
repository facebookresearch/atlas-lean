/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionBadCells
public import MathlibExt.Probability.Process.ReactionDecodedTest
public import MathlibExt.Probability.Process.ReactionMatchedCell
public import MathlibExt.Probability.Process.ReactionPaddedCellIdentity

/-! # Matching cells up to the first bad event -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonProcess

-- Two functions match the endpoints of each cell in the prefix and each makes at most one step in
-- that cell. Their step times can differ, including at right endpoints.
def MatchedStepPrefix {E : Type*} (s : ℕ → ℝ≥0) (K : ℕ) (X Y : ℝ≥0 → E) : Prop :=
  (∀ m ≤ K, X (s m) = Y (s m)) ∧
    ∀ m < K, HasAtMostOneStep (s m) (s (m + 1)) X ∧ HasAtMostOneStep (s m) (s (m + 1)) Y

-- The common rate envelope needed at a split boundary, including the one-jump neighbours of both
-- local endpoints and the joint endpoint.
def HasCellRateEnvelope {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (x z : Fin d → ℤ) (M : ℝ≥0) : Prop :=
  RatesBoundAtNeighbours (fun i a ↦ r i (integerVector d a)) ζ x M ∧
    RatesBoundAtNeighbours (fun i a ↦ r' i (integerVector d a)) ζ z M ∧
    RatesBoundAtNeighbours (fun i a ↦ jointSplitRate r r' i (integerVector (d + d) a))
      (jointSplitJump ζ) (jointState x z) M

-- A good prefix matches the split and local paths cell by cell. Keep the original split path and
-- use the common blocks constructed from it. If each cell of the prefix has at most one firing in
-- its local envelope, the two decoded local paths match the split endpoints and step at most once
-- per cell. The rates only need to be bounded at the specified neighbourhoods.
--
-- Source: derived here by endpoint induction using the deterministic one-event cell comparison.
theorem matches_commonBlocks_of_good_prefix {Ω : Type*} {d R : ℕ}
    (N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X Z : Ω → ReactionPath d)
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (ζ : Fin R → Fin d → ℤ)
    (s : ℕ → ℝ≥0) (hs : IsPartition s) (K : ℕ) (M : ℝ≥0) (p : Ω × (ℕ → Ω))
    (hN : GoodCountFamily (fun i t ↦ N i t p.1))
    (hPad : ∀ m, GoodCountFamily (fun i t ↦ N i t (p.2 m)))
    (hLatX : ∀ t, X p.1 t ∈ range (integerVector d))
    (hLatZ : ∀ t, Z p.1 t ∈ range (integerVector d))
    (hI : ∀ T : ℝ≥0, ∀ i : Fin 3 × Fin R,
      IntegrableOn (fun v : ℝ ↦ (splitRate d R r r' i.1 i.2 (X p.1 v.toNNReal)
        (Z p.1 v.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hS : ∀ t, jointState (X p.1 t) (Z p.1 t) = integerVector (d + d)
      (jointState (I p.1) (I p.1)) + ∑ i, N i (intensityClock
        (fun v ↦ splitRate d R r r' i.1 i.2 (X p.1 v) (Z p.1 v)) 0 t) p.1 •
          integerVector (d + d) (jointSplitJump ζ i))
    (hRates : ∀ m < K, HasCellRateEnvelope r r' ζ (readIntegerState d (X p.1 (s m)))
      (readIntegerState d (Z p.1 (s m))) M)
    (hGood : ∀ m < K, ∑ i, paddedBlocksAlongSplit N I X Z r r' s hs m p i
      (M * (s (m + 1) - s m)) ≤ 1) :
    let C := commonBlocksAlongSplit N I X Z r r' s hs
    let data : LocalDriverData d R := (I p.1, fun m ↦ C m p)
    MatchedStepPrefix s K (X p.1).toFun (fun t ↦ decodeLocalEval r ζ hs t data) ∧
      MatchedStepPrefix s K (Z p.1).toFun (fun t ↦ decodeLocalEval r' ζ hs t data) := by
  intro C data
  let W (ω : Ω) (t : ℝ≥0) := jointState (X ω t) (Z ω t)
  let J (ω : Ω) := jointState (I ω) (I ω)
  let rS := jointSplitRate r r'
  let zS := jointSplitJump ζ
  let B (m : ℕ) := paddedBlocksAlongSplit N I X Z r r' s hs m p
  let x (m : ℕ) := readIntegerState d (X p.1 (s m))
  let z (m : ℕ) := readIntegerState d (Z p.1 (s m))
  have hx (m : ℕ) : integerVector d (x m) = X p.1 (s m) := integerVector_readIntegerState (hLatX _)
  have hz (m : ℕ) : integerVector d (z m) = Z p.1 (s m) := integerVector_readIntegerState (hLatZ _)
  have hW : IsRightContinuous (W p.1) :=
    ((X p.1).cadlag.isRightContinuous.continuous_comp₂ (Z p.1).cadlag.isRightContinuous)
      (continuous_jointState continuous_fst continuous_snd)
  have hWI (T : ℝ≥0) (i : Fin 3 × Fin R) :
      IntegrableOn (fun v : ℝ ↦ (rS i (W p.1 v.toNNReal) : ℝ)) (Icc 0 (T : ℝ)) := by
    simpa only [rS, W, jointSplitRate, jointLeft_jointState, jointRight_jointState] using hI T i
  have hWE (t : ℝ≥0) : W p.1 t = integerVector (d + d) (J p.1) +
      ∑ i, N i (intensityClock (rS i ∘ W p.1) 0 t) p.1 • integerVector (d + d) (zS i) := by
    simpa only [W, J, rS, zS, Function.comp_def, jointSplitRate,
      jointLeft_jointState, jointRight_jointState] using hS t
  have hB (m : ℕ) : GoodCountFamily (B m) :=
    goodCountFamily_paddedReactionDrivers (hs.2.1.monotone (Nat.le_succ m)) N J W rS p.1
      (fun i t ↦ N i t (p.2 m)) hN (hPad m)
  have hc (m : ℕ) : C m p = commonCellDrivers (fun k ↦ r k (integerVector d (x m)))
      (fun k ↦ r' k (integerVector d (z m))) (s (m + 1) - s m) (B m) := by
    have hL : jointLeft (W p.1 (s m)) = X p.1 (s m) := jointLeft_jointState _ _
    have hR : jointRight (W p.1 (s m)) = Z p.1 (s m) := jointRight_jointState _ _
    unfold C commonBlocksAlongSplit commonBlockOfHistory spliceAtState
    change commonCellDrivers (fun k ↦ r k (integerVector d (readIntegerState d
      (jointLeft (W p.1 (s m)))))) (fun k ↦ r' k (integerVector d (readIntegerState d
      (jointRight (W p.1 (s m)))))) _ (B m) = _
    rw [hL, hR]
  have hC (m : ℕ) : GoodCountFamily (C m p) := by
    rw [hc m]
    intro k
    exact ⟨monotone_appendCount _ (hB m _).1 (hB m _).1 (hB m _).2.2,
      rightContinuous_appendCount _ (hB m _).2.1 (hB m _).2.1 (hB m _).2.2,
      appendCount_zero _ (hB m _).2.2⟩
  have hStart : W p.1 0 = integerVector (d + d) (J p.1) := by
    have he := hWE 0
    simpa only [intensityClock, NNReal.coe_zero, Ioc_self, setIntegral_empty, Real.toNNReal_zero,
      (fun i ↦ (hN i).2.2), zero_nsmul, Finset.sum_const_zero, add_zero] using he
  have hCell (m : ℕ) (hm : m < K) := by
    let hst := hs.2.1.monotone (Nat.le_succ m)
    have hE := time_change_on_padded_cell N J W rS zS p.1 hst (fun i t ↦ N i t (p.2 m))
      (fun i ↦ (hN i).1) (fun i ↦ (hN i).2.1) (fun i ↦ (hPad m i).2.1)
      (fun i ↦ (hPad m i).2.2) (hWI (s (m + 1))) (fun t _ ↦ hWE t)
    have hs0 : W p.1 (s m) = integerVector (d + d) (jointState (x m) (z m)) := by
      rw [jointState_integerVector, hx, hz]
    exact match_oneEvent_cell (x m) (z m) ζ r r' (s (m + 1) - s m) M (B m)
      (fun t ↦ W p.1 (s m + t)) (fun i ↦ (hB m i).1) (fun i ↦ (hB m i).2.1)
      (fun i ↦ (hB m i).2.2) (hGood m hm) (hRates m hm).1 (hRates m hm).2.1 (hRates m hm).2.2
      (isRightContinuous_reaction_shift hW _) (fun t ht ↦ hs0 ▸ hE t ht)
  have hEndpoint (m : ℕ) (hm : m ≤ K) :
      integerVector d (decodeLocalEndpoint r ζ s data m) = X p.1 (s m) ∧
      integerVector d (decodeLocalEndpoint r' ζ s data m) = Z p.1 (s m) := by
    induction m with
    | zero =>
      rw [hs.1]
      have hStart' := hStart
      rw [jointState_integerVector] at hStart'
      change integerVector d (I p.1) = X p.1 0 ∧ integerVector d (I p.1) = Z p.1 0
      exact ⟨by simpa only [W, J, jointLeft_jointState] using (congrArg jointLeft hStart').symm,
        by simpa only [W, J, jointRight_jointState] using (congrArg jointRight hStart').symm⟩
    | succ m ih =>
      obtain ⟨heX, heZ⟩ := ih (Nat.le_of_succ_le hm)
      have hx' : decodeLocalEndpoint r ζ s data m = x m := integerVector_eq_of_dist_lt_one
        (by rw [heX, hx, dist_self]; exact zero_lt_one)
      have hz' : decodeLocalEndpoint r' ζ s data m = z m := integerVector_eq_of_dist_lt_one
        (by rw [heZ, hz, dist_self]; exact zero_lt_one)
      have he := hCell m (Nat.lt_of_succ_le hm)
      have hst := hs.2.1.monotone (Nat.le_succ m)
      simp only [add_tsub_cancel_of_le hst, W, jointLeft_jointState, jointRight_jointState] at he
      constructor
      · change integerVector d (decodeReactionState r ζ (s (m + 1) - s m)
          (decodeLocalEndpoint r ζ s data m, C m p)) = _
        rw [hx', hc]
        exact he.1
      · change integerVector d (decodeReactionState r' ζ (s (m + 1) - s m)
          (decodeLocalEndpoint r' ζ s data m, C m p)) = _
        rw [hz', hc]
        exact he.2.1
  have hd (r₀ : Fin R → (Fin d → ℝ) → ℝ≥0) (m : ℕ) (t : ℝ≥0)
      (ht : t ∈ Icc (s m) (s (m + 1))) :=
    decodeLocalEval_eq_inCell r₀ ζ hs data (fun m i ↦ (hC m i).1)
      (fun m i ↦ (hC m i).2.1) (fun m i ↦ (hC m i).2.2) ht
  have hAt (r₀ : Fin R → (Fin d → ℝ) → ℝ≥0) (m : ℕ) :
      decodeLocalEval r₀ ζ hs (s m) data = integerVector d (decodeLocalEndpoint r₀ ζ s data m) := by
    rw [hd r₀ m _ ⟨le_rfl, hs.2.1.monotone (Nat.le_succ m)⟩, decodeLocalInCell, tsub_self]
    rw [decodeReactionState_zero _ _ _ _ (fun i ↦ (hC m i).1)
      (fun i ↦ (hC m i).2.1) (fun i ↦ (hC m i).2.2)]
  refine ⟨⟨fun m hm ↦ (hEndpoint m hm).1.symm.trans (hAt r m).symm, ?_⟩,
    ⟨fun m hm ↦ (hEndpoint m hm).2.symm.trans (hAt r' m).symm, ?_⟩⟩
  · intro m hm
    have he := hCell m hm
    have hst := hs.2.1.monotone (Nat.le_succ m)
    have hStart' : decodeLocalEndpoint r ζ s data m = x m := integerVector_eq_of_dist_lt_one
      (by rw [(hEndpoint m hm.le).1, hx, dist_self]; exact zero_lt_one)
    have hStep := (he.2.2.1.comp jointLeft).congr zero_le (fun t _ ↦
      jointLeft_jointState (X p.1 (s m + t)) (Z p.1 (s m + t)))
    refine ⟨HasAtMostOneStep.of_shift hst hStep,
      HasAtMostOneStep.of_shift hst (he.2.2.2.1.congr zero_le (fun t ht ↦ ?_))⟩
    have ht' : s m + t ∈ Icc (s m) (s (m + 1)) := ⟨le_add_of_nonneg_right zero_le,
      (add_le_add_right ht.2 (s m)).trans_eq (add_tsub_cancel_of_le hst)⟩
    rw [hd r m _ ht', decodeLocalInCell, add_tsub_cancel_left, hStart']
    change _ = integerVector d (decodeReactionState r ζ t (x m, C m p))
    rw [hc]
  · intro m hm
    have he := hCell m hm
    have hst := hs.2.1.monotone (Nat.le_succ m)
    have hStart' : decodeLocalEndpoint r' ζ s data m = z m := integerVector_eq_of_dist_lt_one
      (by rw [(hEndpoint m hm.le).2, hz, dist_self]; exact zero_lt_one)
    have hStep := (he.2.2.1.comp jointRight).congr zero_le (fun t _ ↦
      jointRight_jointState (X p.1 (s m + t)) (Z p.1 (s m + t)))
    refine ⟨HasAtMostOneStep.of_shift hst hStep,
      HasAtMostOneStep.of_shift hst (he.2.2.2.2.congr zero_le (fun t ht ↦ ?_))⟩
    have ht' : s m + t ∈ Icc (s m) (s (m + 1)) := ⟨le_add_of_nonneg_right zero_le,
      (add_le_add_right ht.2 (s m)).trans_eq (add_tsub_cancel_of_le hst)⟩
    rw [hd r' m _ ht', decodeLocalInCell, add_tsub_cancel_left, hStart']
    change _ = integerVector d (decodeReactionState r' ζ t (z m, C m p))
    rw [hc]

end ProbabilityTheory.ReactionTimeChange
