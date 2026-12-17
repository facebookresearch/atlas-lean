/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.DynamicInattentionLogit
import Mathlib.Tactic

open DynamicInattention Filter
open scoped BigOperators ENNReal

private abbrev States : ℕ → Type := fun _ => Unit

private noncomputable def zeroDiscountModel : Model (Fin 2) Unit States where
  prior t := PMF.pure fun _ => ()
  nextState _ _ := PMF.pure ()
  prior_step := by
    intro t θ k
    cases k
    have h : Fin.snoc θ () = (fun _ => ()) := Subsingleton.elim _ _
    rw [h]
    have e : θ = (fun _ => ()) := Subsingleton.elim _ _
    rw [e]
    simp
  signal _ _ _ := PMF.pure ()
  flow t _ _ a := if t = 1 ∧ a = 1 then 1 else 0
  bounded_flow := by
    refine ⟨1, fun t θ a b => ?_⟩
    split <;> norm_num
  discount t := if t = 0 then 1 else 0
  discount_mem t := by split <;> simp
  eventually_discounted := by
    refine ⟨0, zero_lt_one, eventually_atTop.mpr ⟨1, fun t ht => ?_⟩⟩
    simp [show t ≠ 0 by omega]

private noncomputable def fairDefault : DefaultRule (Fin 2) Unit := fun _ _ =>
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2 : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin 2) _ => by norm_num)]
    norm_num [Fin.sum_univ_two])

private lemma sum_toReal (q : PMF (Fin 2)) : ∑ a, (q a).toReal = 1 := by
  have h : ∑ a, q a = 1 := by simpa only [tsum_fintype] using q.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => q.apply_ne_top a), h, ENNReal.toReal_one]

private noncomputable def periodValue (q : DefaultRule (Fin 2) Unit) :
    Continuation (Fin 2) Unit States := fun t w =>
  Real.log (∑ a, (q t w.2 a).toReal *
    Real.exp (zeroDiscountModel.flow t w.1 (fun i => (w.2 i).1) a))

private lemma periodValue_zero (q : DefaultRule (Fin 2) Unit)
    (w : History (Fin 2) Unit States 0) : periodValue q 0 w = 0 := by
  have hzero (a : Fin 2) :
      zeroDiscountModel.flow 0 w.1 (fun i => (w.2 i).1) a = 0 := by
    simp [zeroDiscountModel]
  simp only [periodValue, hzero, Real.exp_zero, mul_one, sum_toReal, Real.log_one]

private lemma periodValue_bellman (q : DefaultRule (Fin 2) Unit) :
    zeroDiscountModel.IsBellmanContinuation (zeroDiscountModel.biasedPayoff q) (periodValue q) := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · intro t w
    let s := ∑ a, (q t w.2 a).toReal *
      Real.exp (zeroDiscountModel.flow t w.1 (fun i => (w.2 i).1) a)
    have hlo : 1 ≤ s := by
      calc
        1 = ∑ a, (q t w.2 a).toReal := (sum_toReal _).symm
        _ ≤ s := by
          apply Finset.sum_le_sum
          intro a _
          calc
            (q t w.2 a).toReal = (q t w.2 a).toReal * 1 := (mul_one _).symm
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
              rw [← Real.exp_zero]
              apply Real.exp_le_exp.mpr
              simp only [zeroDiscountModel]
              split <;> norm_num
    have hhi : s ≤ Real.exp 1 := by
      calc
        s ≤ ∑ a, (q t w.2 a).toReal * Real.exp 1 := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          apply Real.exp_le_exp.mpr
          simp only [zeroDiscountModel]
          split <;> norm_num
        _ = Real.exp 1 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    change |Real.log s| ≤ 1
    rw [abs_of_nonneg (Real.log_nonneg hlo)]
    exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le hlo)).mpr hhi
  · intro t w
    refine ⟨zeroDiscountModel.biasedNormalizer_pos q (periodValue q) t w, ?_⟩
    simp only [periodValue, zeroDiscountModel.biasedLogitWeight]
    have h : zeroDiscountModel.discount (t+1) = 0 := by simp [zeroDiscountModel]
    simp only [h, zero_mul, add_zero]

private lemma optimal_fairDefault :
    zeroDiscountModel.IsOptimalDefault fairDefault (periodValue fairDefault) := by
  refine ⟨periodValue_bellman _, fun r => ⟨periodValue r, periodValue_bellman r⟩, ?_⟩
  intro r V hV
  have hr (w : History (Fin 2) Unit States 0) : V 0 w = 0 := by
    have h := (hV.2 0 w).2
    have hd : zeroDiscountModel.discount (0+1) = 0 := rfl
    have hu (a : Fin 2) :
        zeroDiscountModel.flow 0 w.1 (fun i => (w.2 i).1) a = 0 := by
      simp [zeroDiscountModel]
    simpa only [zeroDiscountModel.biasedLogitWeight, hd, zero_mul, add_zero, hu, Real.exp_zero,
      mul_one, sum_toReal, Real.log_one] using h
  simp [Model.initialLogitValue, hr, periodValue_zero]

-- This is a genuine optimal default and logit rule, not an instance assumed to exist.
example : ∃ p, zeroDiscountModel.IsOptimalDefault fairDefault (periodValue fairDefault) ∧
    zeroDiscountModel.IsDynamicLogit (zeroDiscountModel.biasedPayoff fairDefault)
      (periodValue fairDefault) p ∧ zeroDiscountModel.discountProduct 1 = 0 := by
  exact ⟨_, optimal_fairDefault,
    zeroDiscountModel.isDynamicLogit_defaultLogitRule _ _ (periodValue_bellman _),
    by simp [Model.discountProduct, Finset.prod_range_succ, zeroDiscountModel]⟩

-- At second-period histories the two action probabilities differ, unlike the default.
private lemma late_skew (w : History (Fin 2) Unit States 1) :
    let p := zeroDiscountModel.defaultLogitRule fairDefault (periodValue fairDefault)
    (p 1 w 0).toReal < (p 1 w 1).toReal := by
  dsimp only
  let V := periodValue fairDefault
  have hp := zeroDiscountModel.isDynamicLogit_defaultLogitRule fairDefault V (periodValue_bellman _)
  change ((zeroDiscountModel.defaultLogitRule fairDefault V 1 w) 0).toReal <
    ((zeroDiscountModel.defaultLogitRule fairDefault V 1 w) 1).toReal
  rw [hp.2 1 w 0, hp.2 1 w 1]
  apply (div_lt_div_iff_of_pos_right (zeroDiscountModel.biasedNormalizer_pos _ _ _ _)).mpr
  simp only [zeroDiscountModel.biasedLogitWeight, fairDefault, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have h : zeroDiscountModel.discount 2 = 0 := rfl
  simp only [h, zero_mul, add_zero]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.exp_lt_exp.mpr
  simp [zeroDiscountModel]

private noncomputable def logit :=
  zeroDiscountModel.defaultLogitRule fairDefault (periodValue fairDefault)

private def firstHistory : History (Fin 2) Unit States 0 := (fun _ => (), Fin.elim0)
private def lateNode : DecisionNode (Fin 2) Unit 1 := Fin.snoc Fin.elim0 (0, ())
private def lateHistory : History (Fin 2) Unit States 1 := (fun _ => (), lateNode)

private lemma lateNode_reached : zeroDiscountModel.nodeLaw logit 1 lateNode ≠ 0 := by
  apply (PMF.mem_support_iff _ _).mp
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨lateHistory, ?_, rfl⟩
  change lateHistory ∈
    ((zeroDiscountModel.inducedHistory logit 0).bind fun w =>
      (logit 0 w).bind (zeroDiscountModel.transition 0 w)).support
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨firstHistory, ?_, ?_⟩
  · change firstHistory ∈ ((PMF.pure (fun _ => ()) : PMF (StateHistory States 0)).map
        fun θ => (θ, Fin.elim0)).support
    rw [PMF.pure_map]
    simp [firstHistory]
  · apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨0, ?_, ?_⟩
    · apply (PMF.mem_support_iff _ _).mpr
      have hp := zeroDiscountModel.isDynamicLogit_defaultLogitRule fairDefault _
        (periodValue_bellman fairDefault)
      have h := hp.2 0 firstHistory 0
      rw [zeroDiscountModel.biasedLogitWeight] at h
      have hq : 0 < (fairDefault 0 firstHistory.2 0).toReal := by
        simp [fairDefault]
      have hpos : 0 < (logit 0 firstHistory 0).toReal := by
        change 0 < ((zeroDiscountModel.defaultLogitRule fairDefault
          (periodValue fairDefault) 0 firstHistory) 0).toReal
        rw [h]
        exact div_pos (mul_pos hq (Real.exp_pos _))
          (zeroDiscountModel.biasedNormalizer_pos _ _ _ _)
      exact fun hn => (ne_of_gt hpos) (by simp [hn])
    · change lateHistory ∈ ((PMF.pure () : PMF Unit).bind fun y =>
        (PMF.pure () : PMF Unit).map fun k =>
          (Fin.snoc firstHistory.1 k, Fin.snoc firstHistory.2 (0, y))).support
      rw [PMF.pure_bind, PMF.pure_map]
      have h : (Fin.snoc firstHistory.1 (), Fin.snoc firstHistory.2 (0, ())) = lateHistory :=
        Prod.ext (Subsingleton.elim _ _) rfl
      rw [h]
      simp

-- The zero-discount period is reached with positive probability, yet the action law is skewed.
example : zeroDiscountModel.nodeLaw logit 1 lateNode ≠ 0 ∧
    (logit 1 lateHistory 0).toReal < (logit 1 lateHistory 1).toReal :=
  ⟨lateNode_reached, late_skew lateHistory⟩

-- The unrestricted agreement clause would identify both logit masses with the uniform default.
example : ¬ zeroDiscountModel.AgreesAtReachedNodes logit fairDefault := by
  intro h
  classical
  let history := zeroDiscountModel.inducedHistory logit 1
  have onlyLate (w : History (Fin 2) Unit States 1) (hw : w.2 = lateNode) :
      w = lateHistory := Prod.ext (Subsingleton.elim _ _) hw
  have hn : zeroDiscountModel.nodeLaw logit 1 lateNode = history lateHistory := by
    change (history.map Prod.snd) lateNode = history lateHistory
    rw [PMF.map_apply, tsum_eq_single lateHistory]
    · simp [lateHistory]
    · intro w hw
      have hz : lateNode ≠ w.2 := fun he => hw (onlyLate w he.symm)
      simp [hz]
  have hj (a : Fin 2) : ((zeroDiscountModel.actionJoint logit 1).map Prod.snd) (a, lateNode) =
      history lateHistory * logit 1 lateHistory a := by
    change ((history.bind fun w => (logit 1 w).map fun b => (w.1, b, w.2)).map Prod.snd)
      (a, lateNode) = _
    rw [PMF.map_bind, PMF.bind_apply]
    simp only [PMF.map_comp]
    change (∑' w, history w * ((logit 1 w).map fun b => (b, w.2)) (a, lateNode)) = _
    rw [tsum_eq_single lateHistory]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single a]
      · simp [lateHistory]
      · intro b hb
        have hneq : (a, lateNode) ≠ (b, lateHistory.2) := fun he =>
          hb (congrArg Prod.fst he).symm
        simp [hneq]
    · intro w hw
      have hzero : ((logit 1 w).map fun b => (b, w.2)) (a, lateNode) = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun b => ?_
        have hneq : (a, lateNode) ≠ (b, w.2) := fun he =>
          hw (onlyLate w (congrArg Prod.snd he).symm)
        simp [hneq]
      rw [hzero, mul_zero]
  have hc (a : Fin 2) : history lateHistory * logit 1 lateHistory a =
      history lateHistory * fairDefault 1 lateNode a := by
    simpa only [hj, hn] using h 1 lateNode lateNode_reached a
  have he : history lateHistory * logit 1 lateHistory 0 =
      history lateHistory * logit 1 lateHistory 1 := by
    rw [hc 0, hc 1]
    rfl
  have hm : 0 < (history lateHistory).toReal :=
    ENNReal.toReal_pos (hn ▸ lateNode_reached) (history.apply_ne_top lateHistory)
  have hreal := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_mul] at hreal
  exact (ne_of_lt (late_skew lateHistory)) (mul_left_cancel₀ hm.ne' hreal)
