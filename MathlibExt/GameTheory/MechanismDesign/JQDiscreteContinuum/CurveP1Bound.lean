/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.CutoffCases
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PreprocessedObjective
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The curve-level P1 bound

The retained family and the step constants are determined by the curves and `ε`.
The two tail budgets are the inputs of the checked preprocessing-loss theorem.
The comparison uses the alternative share rule, and its subject is the virtual
P1 integral. No mechanism-level interpretation is required here.
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw

/-- `P1TailBudget t r p C` asserts the existence of `A : ℕ → ℝ` with `∫ x in Ioi p, (1 -
virtualCDF (r i) x) ≤ A i` and `0 ≤ A i` for all `i ∈ t`, and `∑ i ∈ t, Real.log (1 + A i) ≤ C`. -/
def P1TailBudget (t : Finset ℕ) (r : ℕ → ℝ → ℝ) (p C : ℝ) : Prop :=
  ∃ A : ℕ → ℝ, (∀ i ∈ t, (∫ x in Ioi p, (1 - virtualCDF (r i) x)) ≤ A i) ∧
    (∀ i ∈ t, 0 ≤ A i) ∧ ∑ i ∈ t, Real.log (1 + A i) ≤ C

/-- `prepRetained t r ε` is the subset of `i ∈ t` whose cutoff `a = virtualQuantile (r i) (1 +
ε)` satisfies `0 < a` and `(1 + ε) * a < r i a`. -/
noncomputable def prepRetained (t : Finset ℕ) (r : ℕ → ℝ → ℝ) (ε : ℝ) : Finset ℕ := by
  classical
  exact t.filter fun i => let a := virtualQuantile (r i) (1 + ε)
    0 < a ∧ (1 + ε) * a < r i a

/-- For `0 < ε < 1` and curves `r i`, `i ∈ t`, concave and continuous on `[0, 1]` with `0 ≤ r i
0` and `0 ≤ r i 1`, if `sellQuantile (r i) x < 1` and `∑ i ∈ t, buyerPot (r i) x ≤ R x` for
every `x > 1`, and `P1TailBudget t r 2 (R 2)` and `P1TailBudget t r (Rinv ε) ε` hold, then
`discreteP1Objective t r ≤ cStar + 5 * ε`. -/
theorem discreteP1Objective_le_cStar_add {t : Finset ℕ} {r : ℕ → ℝ → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (r i))
    (hcont : ∀ i ∈ t, ContinuousOn (r i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ r i 0) (hr1 : ∀ i ∈ t, 0 ≤ r i 1)
    (hsell : ∀ i ∈ t, ∀ x > 1, sellQuantile (r i) x < 1)
    (hC2 : ∀ x > 1, ∑ i ∈ t, buyerPot (r i) x ≤ R x)
    (hB₂ : P1TailBudget t r 2 (R 2)) (hBu : P1TailBudget t r (Rinv ε) ε) :
    discreteP1Objective t r ≤ cStar + 5 * ε := by
  classical
  let s := prepRetained t r ε
  have hst : s ⊆ t := Finset.filter_subset _ _
  have hk (i : ℕ) (hi : i ∈ t) : i ∈ s ↔ 0 < virtualQuantile (r i) (1 + ε) ∧
      (1 + ε) * virtualQuantile (r i) (1 + ε) < r i (virtualQuantile (r i) (1 + ε)) := by
    change i ∈ prepRetained t r ε ↔ _
    rw [prepRetained, Finset.mem_filter]
    exact and_iff_right hi
  have hc : 1 < 1 + ε := by linarith only [hε0]
  have ha1 (i : ℕ) (hi : i ∈ t) : virtualQuantile (r i) (1 + ε) < 1 :=
    virtualQuantile_lt_one (hr i hi) (hr0 i hi) (hsell i hi _ hc)
  obtain ⟨A, hA, hAn, hAl⟩ := hB₂
  obtain ⟨B, hB, hBn, hBl⟩ := hBu
  by_cases hn : s.Nonempty
  · let v i := segV (r i) (1 + ε) (Rinv ε)
    let S := prepStateT s r ε
    let δ := slackParam ε (prepPot s r ε)
    let κ := ∏ i ∈ s, (1 - sellQuantile (S.rr i) (v i))
    have hG : GoodT v δ S := prep_goodT hst hε0 hε1 (fun i hi => hr i (hst hi))
      (fun i hi => hcont i (hst hi)) (fun i hi => hr0 i (hst hi)) (fun i hi => hr1 i (hst hi))
      (fun i hi => hsell i (hst hi)) hC2 (fun i hi => ((hk i (hst hi)).mp hi).1)
      (fun i hi => ha1 i (hst hi)) (fun i hi => ((hk i (hst hi)).mp hi).2)
    have hTop (i : ℕ) (hi : i ∈ s) : TopState (S.rr i) (S.lam i) (v i) (S.UU i) :=
      (hG.1 i hi).1
    obtain ⟨k, hkS, hmin⟩ := Finset.exists_max_image s (fun i => -v i) hn
    let vs := v k
    have hvs (i : ℕ) (hi : i ∈ s) : vs ≤ v i := neg_le_neg_iff.mp (hmin i hi)
    have hv : 1 < vs := (hTop k hkS).one_lt
    have hκ : 0 < κ := Finset.prod_pos fun i hi => sub_pos.mpr (hTop i hi).sell_lt_one
    have h31 := ineq31_curves hst hε0 (fun i hi => hcont i (hst hi))
      (fun i hi => (hTop i hi).zero.ge) (fun i hi => hsell i (hst hi)) hC2
    have hδ0 : 0 < δ :=
      lt_of_lt_of_le (by positivity : 0 < ε ^ 2 / 16) (slackParam_ge hε0 hε1 h31)
    have hδu : δ ≤ ε / 2 := slackParam_le hε0 hε1 h31 (by
      unfold prepPot
      exact Finset.sum_nonneg fun _ _ => buyerPot_nonneg_all _
        (zero_lt_one.trans (one_lt_Rinv hε0)).le)
    have hδ1 : δ ≤ 1 / 2 := by linarith only [hδu, hε1]
    let Ds := (vs - 1) / (3 * S.γ ^ 2) * κ * δ
    have hDs : 0 < Ds := stepSize_pos hv (zero_lt_one.trans hG.2.2.1) hκ hδ0
    have hm : ObjectiveStepMargin vs S.γ κ δ Ds := ⟨hv, hG.2.2.1, hδ0, hδ1, hκ, rfl⟩
    obtain ⟨N, hGood, _, _, hbound⟩ := discreteP1Objective_le_prepared_terminal_add hst hε0 hε1
      hr hcont hr0 hr1 ha1 hk (fun i hi => hsell i (hst hi)) hC2
      hA hAn hAl hB hBn hBl hm hDs hvs le_rfl le_rfl
    let U := ((stepGT hDs)^[N] ⟨S, hGood⟩)
    have hU : 1 < U.1.γ := U.2.2.2.1
    have hterm : contValue U.1.γ ≤ cStar :=
      (antitone_contValue hU.le).trans_eq contValue_one
    exact hbound.trans (add_le_add_left hterm (5 * ε))
  · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hd (i : ℕ) (hi : i ∈ t) (hnS : i ∉ s) :
        virtualQuantile (r i) (1 + ε) = 0 ∨
          r i (virtualQuantile (r i) (1 + ε)) ≤ (1 + ε) * virtualQuantile (r i) (1 + ε) := by
      rcases eq_or_lt_of_le (virtualQuantile_nonneg (r := r i) (1 + ε)) with he | hp
      · exact Or.inl he.symm
      · exact Or.inr (not_lt.mp fun hstrict => hnS ((hk i hi).mpr ⟨hp, hstrict⟩))
    have hb := discreteP1Objective_le_preprocessed_add hst hε0 hε1
      (show (1 : ℝ) < 2 by norm_num) hr hcont hr0 hr1 ha1 hd hA hAn hAl hB hBn hBl
    change discreteP1Objective t r ≤ hybridP1Objective s (fun i => prepCurve (r i) ε) 2 +
      5 * ε at hb
    rw [hz] at hb
    have he : hybridP1Objective (∅ : Finset ℕ) (fun i => prepCurve (r i) ε) 2 = contValue 2 := by
      simp [hybridP1Objective, hybridCDFProduct, contValue]
    rw [he] at hb
    have hterm : contValue 2 ≤ cStar :=
      (antitone_contValue (by norm_num : (1 : ℝ) ≤ 2)).trans_eq contValue_one
    exact hb.trans (add_le_add_left hterm (5 * ε))

/-- For curves `r i`, `i ∈ t`, concave and continuous on `[0, 1]` with `0 ≤ r i 0` and `0 ≤ r i
1`, if `sellQuantile (r i) x < 1` and `∑ i ∈ t, buyerPot (r i) x ≤ R x` for every `x > 1`,
`P1TailBudget t r 2 (R 2)` holds, and `P1TailBudget t r (Rinv ε) ε` holds for every `0 < ε < 1`,
then `discreteP1Objective t r ≤ cStar`. -/
theorem discreteP1Objective_le_cStar {t : Finset ℕ} {r : ℕ → ℝ → ℝ}
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (r i))
    (hcont : ∀ i ∈ t, ContinuousOn (r i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ r i 0) (hr1 : ∀ i ∈ t, 0 ≤ r i 1)
    (hsell : ∀ i ∈ t, ∀ x > 1, sellQuantile (r i) x < 1)
    (hC2 : ∀ x > 1, ∑ i ∈ t, buyerPot (r i) x ≤ R x)
    (hB₂ : P1TailBudget t r 2 (R 2))
    (hBu : ∀ ε, 0 < ε → ε < 1 → P1TailBudget t r (Rinv ε) ε) :
    discreteP1Objective t r ≤ cStar := by
  by_contra! h
  let gap := discreteP1Objective t r - cStar
  let ε : ℝ := min (1 / 2) (gap / 10)
  have hgap : 0 < gap := sub_pos.mpr h
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hgap (by norm_num))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hb := discreteP1Objective_le_cStar_add hε0 hε1 hr hcont hr0 hr1 hsell hC2 hB₂
    (hBu ε hε0 hε1)
  have hsmall : ε ≤ gap / 10 := min_le_right _ _
  have hle : gap ≤ 5 * ε := by dsimp only [gap]; linarith only [hb]
  linarith only [hle, hsmall, hgap]

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
