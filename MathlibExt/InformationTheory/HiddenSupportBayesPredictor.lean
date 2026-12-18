/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Prediction under a uniform prior on supports of fixed size
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace InformationTheory

-- Possible hidden supports after seeing every member of B.
private def supportCompletions {k : ℕ} (s : ℕ) (B : Finset (Fin k)) :
    Finset (Finset (Fin k)) :=
  ((univ : Finset (Fin k)).powersetCard s).filter (B ⊆ ·)

private lemma supportCompletions_card {k s : ℕ} (B : Finset (Fin k))
    (hB : B.card ≤ s) :
    (supportCompletions s B).card = (k - B.card).choose (s - B.card) := by
  simpa only [supportCompletions, card_univ, Fintype.card_fin] using
    (card_filter_powersetCard_subset B (univ : Finset (Fin k)) s (subset_univ _) hB)

-- The identity is cross-multiplied so it remains valid when there are no
-- unused support slots. In that case there are zero completions containing j.
private lemma supportCompletions_insert {k s : ℕ} (B : Finset (Fin k))
    (hB : B.card ≤ s) (hsk : s ≤ k) {j : Fin k} (hj : j ∉ B) :
    (supportCompletions s (insert j B)).card * (k - B.card) =
      (supportCompletions s B).card * (s - B.card) := by
  classical
  by_cases he : B.card = s
  · have hempty : supportCompletions s (insert j B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      have hsub : insert j B ⊆ A := (mem_filter.mp hA).2
      have hcard : A.card = s :=
        (mem_powersetCard.mp (mem_filter.mp hA).1).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hj] at hle
      omega
    simp [hempty, he]
  · have hBi : (insert j B).card ≤ s := by
      rw [card_insert_of_notMem hj]
      omega
    let m := k - (B.card + 1)
    let r := s - (B.card + 1)
    have hm : k - B.card = m + 1 := by dsimp [m]; omega
    have hr : s - B.card = r + 1 := by dsimp [r]; omega
    rw [supportCompletions_card _ hBi, supportCompletions_card _ hB,
      card_insert_of_notMem hj, hm, hr]
    change m.choose r * (m + 1) = (m + 1).choose (r + 1) * (r + 1)
    exact (Nat.choose_mul_succ_eq m r).trans (Nat.choose_succ_right_eq (m + 1) r).symm

private lemma hiddenSupport_wordLikelihood {k n : ℕ} (x : Fin n → Fin k)
    (A : Finset (Fin k)) (v : ℝ) :
    (∏ t, if x t ∈ A then v else 0) =
      if univ.image x ⊆ A then v ^ n else 0 := by
  classical
  by_cases h : univ.image x ⊆ A
  · have ht (t : Fin n) : x t ∈ A := h (mem_image.mpr ⟨t, mem_univ _, rfl⟩)
    simp [h, ht]
  · rw [ite_eq_right h]
    have hmiss : ∃ t, x t ∉ A := by
      by_contra! hall
      apply h
      intro j hj
      obtain ⟨t, _, rfl⟩ := mem_image.mp hj
      exact hall t
    obtain ⟨t, ht⟩ := hmiss
    exact prod_eq_zero (mem_univ t) (ite_eq_right ht)

private lemma predictive_logScore_max {k : ℕ} (q r : Fin k → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : (∑ j, q j) = 1)
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : (∑ j, r j) = 1)
    (hdom : ∀ j, 0 < q j → 0 < r j) :
    (∑ j, q j * Real.log (r j)) ≤ ∑ j, q j * Real.log (q j) := by
  have hterm (j : Fin k) :
      q j * Real.log (r j) - q j * Real.log (q j) ≤ r j - q j := by
    by_cases hz : q j = 0
    · simpa [hz] using hr0 j
    · have hq : 0 < q j := lt_of_le_of_ne (hq0 j) (Ne.symm hz)
      have hr := hdom j hq
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr hq)
      rw [Real.log_div hr.ne' hq.ne'] at hlog
      calc
        _ = q j * (Real.log (r j) - Real.log (q j)) := by ring
        _ ≤ q j * (r j / q j - 1) := mul_le_mul_of_nonneg_left hlog hq.le
        _ = _ := by field_simp [hq.ne']
  have h := Finset.sum_le_sum (s := univ) fun j _ => hterm j
  simp only [sum_sub_distrib, hq1, hr1, sub_self] at h
  linarith

/-- **Bayesian prediction for an unknown uniform support of fixed size.**

Choose uniformly among the $s$-subsets of a $k$-symbol alphabet, where $0<s<k$.
Given that support, draw the observations independently and uniformly from it.
For a word with observed symbol set $B$ of size at most $s$, its evidence is
positive. The posterior predictive mass is $1/s$ on $B$ and
$(s-|B|)/(s(k-|B|))$ elsewhere. These masses sum to one and maximize the
conditional expected log score among probability forecasts positive on every
outcome of positive predictive mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.10(e), p. 665, asks to show that, for a uniform prior
on supports of fixed size, the Bayes estimator under KL loss is the displayed posterior
predictive law; being this Bayes estimator means maximizing the conditional expected log
score. Evidence positivity is derived here, as is the restriction to forecasts positive
wherever the predictive mass is positive.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem hidden_support_bayes_predictor {k n s : ℕ} (x : Fin n → Fin k)
    (hs : 0 < s) (hsk : s < k) (hobs : (univ.image x).card ≤ s) :
    let B := univ.image x
    let F := (univ : Finset (Fin k)).powersetCard s
    let p := fun (A : Finset (Fin k)) (j : Fin k) =>
      if j ∈ A then (1 : ℝ) / s else 0
    let w := fun A : Finset (Fin k) => (F.card : ℝ)⁻¹ * ∏ t, p A (x t)
    let Z := ∑ A ∈ F, w A
    let q := fun j : Fin k => (∑ A ∈ F, w A * p A j) / Z
    0 < Z ∧
      (∀ j, q j = if j ∈ B then (1 : ℝ) / s
        else ((s : ℝ) - B.card) / ((s : ℝ) * ((k : ℝ) - B.card))) ∧
      (∑ j, q j) = 1 ∧
      ∀ r : Fin k → ℝ, (∀ j, 0 ≤ r j) → (∑ j, r j) = 1 →
        (∀ j, 0 < q j → 0 < r j) →
        (∑ j, q j * Real.log (r j)) ≤ ∑ j, q j * Real.log (q j) := by
  classical
  intro B F p w Z q
  have hB : B.card ≤ s := hobs
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hF : 0 < F.card := by
    change 0 < ((univ : Finset (Fin k)).powersetCard s).card
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos hsk.le
  have hFR : 0 < (F.card : ℝ) := by exact_mod_cast hF
  let C := supportCompletions s B
  have hC : 0 < C.card := by
    change 0 < (supportCompletions s B).card
    rw [supportCompletions_card B hB]
    exact Nat.choose_pos (by omega)
  have hCR : 0 < (C.card : ℝ) := by exact_mod_cast hC
  let K : ℝ := (F.card : ℝ)⁻¹ * ((1 : ℝ) / s) ^ n
  have hK : 0 < K := mul_pos (inv_pos.mpr hFR) (pow_pos (one_div_pos.mpr hsR) _)
  have hw (A : Finset (Fin k)) : w A = if B ⊆ A then K else 0 := by
    change (F.card : ℝ)⁻¹ * (∏ t, if x t ∈ A then (1 : ℝ) / s else 0) = _
    rw [hiddenSupport_wordLikelihood]
    by_cases h : B ⊆ A <;> simp [B, K] at h ⊢
  have countSum (D : Finset (Fin k)) (c : ℝ) :
      (∑ A ∈ F, if D ⊆ A then c else 0) =
        ((supportCompletions s D).card : ℝ) * c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have hZ : Z = (C.card : ℝ) * K := by
    change (∑ A ∈ F, w A) = _
    simp_rw [hw]
    exact countSum B K
  have hZpos : 0 < Z := hZ.symm ▸ mul_pos hCR hK
  have hnum (j : Fin k) :
      (∑ A ∈ F, w A * p A j) =
        ((supportCompletions s (insert j B)).card : ℝ) * (K * (1 / (s : ℝ))) := by
    calc
      _ = ∑ A ∈ F, if insert j B ⊆ A then K * (1 / (s : ℝ)) else 0 := by
        apply sum_congr rfl
        intro A _
        rw [hw A]
        by_cases h : B ⊆ A <;> by_cases hj : j ∈ A <;>
          simp [p, insert_subset_iff, h, hj]
      _ = _ := countSum _ _
  have ratio (j : Fin k) :
      q j = (((supportCompletions s (insert j B)).card : ℝ) / C.card) *
        (1 / (s : ℝ)) := by
    change (∑ A ∈ F, w A * p A j) / Z = _
    rw [hnum, hZ]
    field_simp [hCR.ne', hK.ne', hsR.ne']
  have formula (j : Fin k) :
      q j = if j ∈ B then (1 : ℝ) / s
        else ((s : ℝ) - B.card) / ((s : ℝ) * ((k : ℝ) - B.card)) := by
    rw [ratio]
    by_cases hj : j ∈ B
    · rw [ite_eq_left hj, insert_eq_of_mem hj]
      change ((C.card : ℝ) / C.card) * _ = _
      rw [div_self hCR.ne', one_mul]
    · rw [ite_eq_right hj]
      have hBk : B.card < k := lt_of_le_of_lt hB hsk
      have hd : 0 < (k : ℝ) - B.card := by
        apply sub_pos.mpr
        exact_mod_cast hBk
      have hc :
          ((supportCompletions s (insert j B)).card : ℝ) * ((k - B.card : ℕ) : ℝ) =
            (C.card : ℝ) * ((s - B.card : ℕ) : ℝ) := by
        exact_mod_cast supportCompletions_insert B hB hsk.le hj
      rw [Nat.cast_sub hBk.le, Nat.cast_sub hB] at hc
      have hr :
          ((supportCompletions s (insert j B)).card : ℝ) / C.card =
            ((s : ℝ) - B.card) / ((k : ℝ) - B.card) := by
        apply (div_eq_div_iff hCR.ne' hd.ne').2
        simpa only [mul_comm] using hc
      rw [hr]
      field_simp [hsR.ne', hd.ne']
  have hrow (A : Finset (Fin k)) (hA : A ∈ F) : (∑ j, p A j) = 1 := by
    change (∑ j : Fin k, if j ∈ A then (1 : ℝ) / s else 0) = 1
    have hf : (univ.filter fun j : Fin k => j ∈ A) = A := by ext j; simp
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hA).2]
    field_simp [hsR.ne']
  have hnorm : (∑ j, q j) = 1 := by
    have htot : (∑ j, ∑ A ∈ F, w A * p A j) = Z := by
      calc
        _ = ∑ A ∈ F, ∑ j, w A * p A j := sum_comm
        _ = ∑ A ∈ F, w A := by
          apply sum_congr rfl
          intro A hA
          rw [← mul_sum, hrow A hA, mul_one]
        _ = Z := rfl
    change (∑ j, (∑ A ∈ F, w A * p A j) / Z) = 1
    rw [← sum_div, htot, div_self hZpos.ne']
  have hq0 (j : Fin k) : 0 ≤ q j := by rw [ratio]; positivity
  exact ⟨hZpos, formula, hnorm,
    fun r hr hr1 hdom => predictive_logScore_max q r hq0 hnorm hr hr1 hdom⟩

end InformationTheory
