/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PhyslibExt.Chemistry.FiniteEnsembles
import Mathlib.Data.EReal.BigOperators
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Binned logarithmic score and linear-pool ensembles

A forecasting target takes values in one of finitely many bins. This module
defines the linear pool of an ensemble of forecasts (`linearPool`), the
`Real`-valued expected logarithmic score (`expectedScore`) and Kullback-Leibler
divergence (`klDivergence`), the extended log score (`elog`), and the
`EReal`-valued expected score (`expectedScoreE`), Kullback-Leibler divergence
(`klDivergenceE`) and average score (`avgScoreE`). The main theorem
(`binnedLogScore_propriety_ensembleAdvantage`) proves strict propriety of the
logarithmic score together with the linear-pool advantage.

Source: M. A. Johansson, K. M. Apfeldorf, S. Dobson, et al., "An open challenge
to advance probabilistic forecasting for dengue epidemics", Proc. Natl. Acad.
Sci. USA 116 (2019), Materials and Methods ("Evaluation") and Results,
https://doi.org/10.1073/pnas.1909865116.
-/

@[expose] public section

namespace WantedExt.Biology.BinnedLogScoreWanted

/-- The linear pool (equal-weight ensemble) of the member forecasts `ps`: the forecast
assigning the mean probability `(∑ j, ps j b) / J` to each bin `b`. -/
noncomputable def linearPool {B J : ℕ} (ps : Fin J → Fin B → ℝ) : Fin B → ℝ :=
  fun b => (∑ j, ps j b) / (J : ℝ)

/-- The `Real`-valued expected logarithmic score `∑ b, q b * log (p b)` of the forecast
`p` when the outcome is distributed according to `q` (correct under the support
hypothesis `∀ b, 0 < q b → 0 < p b`). -/
noncomputable def expectedScore {B : ℕ} (q p : Fin B → ℝ) : ℝ :=
  ∑ b, q b * Real.log (p b)

/-- The `Real`-valued Kullback–Leibler divergence `∑ b, q b * log (q b / p b)` of the
forecast `p` from the outcome distribution `q`, in nats (correct under the support
hypothesis `∀ b, 0 < q b → 0 < p b`). -/
noncomputable def klDivergence {B : ℕ} (q p : Fin B → ℝ) : ℝ :=
  ∑ b, q b * Real.log (q b / p b)

/-- The extended logarithmic score: `log x` for `0 < x`, `⊥` (`-∞`) otherwise. -/
noncomputable def elog (x : ℝ) : EReal :=
  if 0 < x then (Real.log x : EReal) else ⊥

/-- The `EReal`-valued expected logarithmic score `∑ b, (q b) * elog (p b)` of the
forecast `p` under the outcome distribution `q`. Zero-weight terms contribute `0`
via `0 * ⊥ = 0`; the score is `⊥` exactly when some bin with positive `q` has
`p = 0`. -/
noncomputable def expectedScoreE {B : ℕ} (q p : Fin B → ℝ) : EReal :=
  ∑ b, (q b : EReal) * elog (p b)

/-- The `EReal`-valued Kullback–Leibler divergence
`∑ b, (q b) * (elog (q b) - elog (p b))` of the forecast `p` from the outcome
distribution `q`, in nats. -/
noncomputable def klDivergenceE {B : ℕ} (q p : Fin B → ℝ) : EReal :=
  ∑ b, (q b : EReal) * (elog (q b) - elog (p b))

/-- The `EReal`-valued average logarithmic score `(∑ i, elog (fs i (os i))) / n`
of the `n` forecasts `fs` at the observed bins `os`. It is `⊥` when any occasion
scores `-∞`. -/
noncomputable def avgScoreE {B n : ℕ} (fs : Fin n → Fin B → ℝ) (os : Fin n → Fin B) : EReal :=
  (∑ i, elog (fs i (os i))) / ((n : ℝ) : EReal)

private lemma elog_of_pos {x : ℝ} (h : 0 < x) : elog x = (Real.log x : EReal) := by
  simp [elog, h]

private lemma elog_of_nonpos {x : ℝ} (h : ¬ 0 < x) : elog x = ⊥ := by
  simp [elog, h]

private lemma elog_eq_bot_iff {x : ℝ} : elog x = ⊥ ↔ ¬ 0 < x := by
  unfold elog
  by_cases h : 0 < x
  · simp [h, EReal.coe_ne_bot]
  · simp [h]

private lemma ereal_sum_eq_bot {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    (∃ i ∈ s, f i = ⊥) → ∑ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hex
      obtain ⟨i, hi, _⟩ := hex
      exact absurd hi (Finset.notMem_empty i)
  | insert i s hi ih =>
      intro hex
      obtain ⟨j, hj, hfj⟩ := hex
      rw [Finset.mem_insert] at hj
      rw [Finset.sum_insert hi]
      rcases hj with rfl | hjs
      · rw [hfj, EReal.bot_add]
      · rw [ih ⟨j, hjs, hfj⟩, EReal.add_bot]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (h : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      rw [Finset.sum_empty]
      exact EReal.zero_ne_bot
  | insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]
      exact ⟨h i (Finset.mem_insert_self i s), ih fun j hj => h j (Finset.mem_insert_of_mem hj)⟩

private lemma ereal_sum_eq_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) : (∃ i ∈ s, f i = ⊤) → ∑ i ∈ s, f i = ⊤ := by
  classical
  revert hbot
  induction s using Finset.induction_on with
  | empty =>
      intro hbot hex
      obtain ⟨i, hi, _⟩ := hex
      exact absurd hi (Finset.notMem_empty i)
  | insert i s hi ih =>
      intro hbot hex
      obtain ⟨j, hj, hfj⟩ := hex
      rw [Finset.mem_insert] at hj
      rw [Finset.sum_insert hi]
      rcases hj with rfl | hjs
      · rw [hfj]
        exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot s f fun k hk =>
          hbot k (Finset.mem_insert_of_mem hk))
      · rw [ih (fun k hk => hbot k (Finset.mem_insert_of_mem hk)) ⟨j, hjs, hfj⟩]
        exact EReal.add_top_of_ne_bot (hbot i (Finset.mem_insert_self i s))

private lemma ereal_coe_pos {N : ℕ} (hN : 0 < N) : (0 : EReal) < ((N : ℝ) : EReal) := by
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact Nat.cast_pos.mpr hN

private lemma klDivergence_eq_neg_sum {B : ℕ} (q p : Fin B → ℝ) :
    klDivergence q p = -∑ b, q b * Real.log (p b / q b) := by
  unfold klDivergence
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← inv_div (q b) (p b), Real.log_inv, mul_neg, neg_neg]

private lemma gibbs_pointwise_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsup : 0 < a → 0 < b) : a * Real.log (b / a) ≤ b - a := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [hb]
  · exact Chemistry.FiniteEnsembles.mul_log_div_le_sub ha
      (hsup (ha.lt_of_ne' ha0))

private lemma gibbs_pointwise_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsup : 0 < a → 0 < b) (hne : a ≠ b) : a * Real.log (b / a) < b - a := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_mul, sub_zero]
    exact lt_of_le_of_ne hb hne
  · exact Chemistry.FiniteEnsembles.mul_log_div_lt_sub ha
      (hsup (ha.lt_of_ne' ha0)) hne

private lemma klDivergence_nonneg {B : ℕ} {q p : Fin B → ℝ} (hq : ∀ b, 0 ≤ q b)
    (hp0 : ∀ b, 0 ≤ p b) (hpq : ∀ b, 0 < q b → 0 < p b)
    (hq1 : ∑ b, q b = 1) (hp1 : ∑ b, p b = 1) : 0 ≤ klDivergence q p := by
  rw [klDivergence_eq_neg_sum, neg_nonneg]
  calc ∑ b, q b * Real.log (p b / q b) ≤ ∑ b, (p b - q b) :=
        Finset.sum_le_sum fun b _ => gibbs_pointwise_le (hq b) (hp0 b) (hpq b)
    _ = 0 := by rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]

private lemma klDivergence_eq_zero_iff {B : ℕ} {q p : Fin B → ℝ} (hq : ∀ b, 0 ≤ q b)
    (hp0 : ∀ b, 0 ≤ p b) (hpq : ∀ b, 0 < q b → 0 < p b)
    (hq1 : ∑ b, q b = 1) (hp1 : ∑ b, p b = 1) :
    klDivergence q p = 0 ↔ p = q := by
  constructor
  · intro hkl
    by_contra hne
    have hqp : q ≠ p := fun h => hne h.symm
    obtain ⟨b, hb⟩ := not_forall.mp (fun h => hqp (funext h))
    have hex : ∃ b ∈ (Finset.univ : Finset (Fin B)),
        q b * Real.log (p b / q b) < p b - q b :=
      ⟨b, Finset.mem_univ b, gibbs_pointwise_lt (hq b) (hp0 b) (hpq b) hb⟩
    have hlt := Finset.sum_lt_sum
      (fun b _ => gibbs_pointwise_le (hq b) (hp0 b) (hpq b)) hex
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hlt
    rw [klDivergence_eq_neg_sum] at hkl
    have hS : ∑ b, q b * Real.log (p b / q b) = 0 := neg_eq_zero.mp hkl
    rw [hS] at hlt
    exact lt_irrefl 0 hlt
  · intro heq
    rw [heq]
    unfold klDivergence
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hqb : q b = 0
    · rw [hqb, zero_mul]
    · rw [div_self hqb, Real.log_one, mul_zero]

private lemma expectedScore_sub_expectedScore {B : ℕ} {q p : Fin B → ℝ}
    (hq : ∀ b, 0 ≤ q b) (hpq : ∀ b, 0 < q b → 0 < p b) :
    expectedScore q q - expectedScore q p = klDivergence q p := by
  unfold expectedScore klDivergence
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hqb : q b = 0
  · simp [hqb]
  · have hqpos : 0 < q b := (hq b).lt_of_ne' hqb
    have hppos : 0 < p b := hpq b hqpos
    rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hppos), mul_sub]

private lemma expectedScore_eq_iff {B : ℕ} {q p : Fin B → ℝ} (hq : ∀ b, 0 ≤ q b)
    (hp0 : ∀ b, 0 ≤ p b) (hpq : ∀ b, 0 < q b → 0 < p b)
    (hq1 : ∑ b, q b = 1) (hp1 : ∑ b, p b = 1) :
    expectedScore q p = expectedScore q q ↔ p = q := by
  have hshort := expectedScore_sub_expectedScore hq hpq
  have hkl := klDivergence_eq_zero_iff hq hp0 hpq hq1 hp1
  constructor
  · intro heq
    apply hkl.mp
    rw [← hshort, heq, sub_self]
  · intro heq
    rw [heq]

private lemma expectedScoreE_eq_coe_of_support {B : ℕ} {q p : Fin B → ℝ}
    (hq : ∀ b, 0 ≤ q b) (hpq : ∀ b, 0 < q b → 0 < p b) :
    expectedScoreE q p = ((expectedScore q p : ℝ) : EReal) := by
  unfold expectedScoreE expectedScore
  rw [EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hqb : q b = 0
  · rw [hqb]
    simp [EReal.coe_zero]
  · have hqpos : 0 < q b := (hq b).lt_of_ne' hqb
    have hppos : 0 < p b := hpq b hqpos
    rw [elog_of_pos hppos, ← EReal.coe_mul]

private lemma klDivergenceE_eq_coe_of_support {B : ℕ} {q p : Fin B → ℝ}
    (hq : ∀ b, 0 ≤ q b) (hpq : ∀ b, 0 < q b → 0 < p b) :
    klDivergenceE q p = ((klDivergence q p : ℝ) : EReal) := by
  unfold klDivergenceE klDivergence
  rw [EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hqb : q b = 0
  · rw [hqb]
    simp [EReal.coe_zero]
  · have hqpos : 0 < q b := (hq b).lt_of_ne' hqb
    have hppos : 0 < p b := hpq b hqpos
    rw [elog_of_pos hqpos, elog_of_pos hppos, ← EReal.coe_sub, ← EReal.coe_mul,
      Real.log_div (ne_of_gt hqpos) (ne_of_gt hppos)]

private lemma expectedScoreE_eq_bot {B : ℕ} {q p : Fin B → ℝ}
    {b : Fin B} (hbq : 0 < q b) (hbp : ¬ 0 < p b) : expectedScoreE q p = ⊥ := by
  unfold expectedScoreE
  refine ereal_sum_eq_bot Finset.univ _ ⟨b, Finset.mem_univ b, ?_⟩
  rw [elog_of_nonpos hbp, EReal.coe_mul_bot_of_pos hbq]

private lemma klDivergenceE_eq_top {B : ℕ} {q p : Fin B → ℝ} (hq : ∀ b, 0 ≤ q b)
    {b : Fin B} (hbq : 0 < q b) (hbp : ¬ 0 < p b) :
    klDivergenceE q p = ⊤ := by
  unfold klDivergenceE
  refine ereal_sum_eq_top Finset.univ _ (fun i _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
  · by_cases hqi : q i = 0
    · rw [hqi, EReal.coe_zero, zero_mul]
      exact EReal.zero_ne_bot
    · have hqpos : 0 < q i := (hq i).lt_of_ne' hqi
      rw [elog_of_pos hqpos]
      by_cases hpi : 0 < p i
      · rw [elog_of_pos hpi, ← EReal.coe_sub, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
      · rw [elog_of_nonpos hpi, EReal.coe_sub_bot, EReal.coe_mul_top_of_pos hqpos]
        exact top_ne_bot
  · rw [elog_of_pos hbq, elog_of_nonpos hbp, EReal.coe_sub_bot,
      EReal.coe_mul_top_of_pos hbq]

private lemma expectedScoreE_sub_expectedScoreE {B : ℕ} {q p : Fin B → ℝ}
    (hq : ∀ b, 0 ≤ q b) :
    expectedScoreE q q - expectedScoreE q p = klDivergenceE q p := by
  by_cases hsup : ∀ b, 0 < q b → 0 < p b
  · rw [expectedScoreE_eq_coe_of_support hq (fun b h => h),
      expectedScoreE_eq_coe_of_support hq hsup,
      klDivergenceE_eq_coe_of_support hq hsup, ← EReal.coe_sub,
      expectedScore_sub_expectedScore hq hsup]
  · obtain ⟨b, hb⟩ := not_forall.mp hsup
    obtain ⟨hbq, hbp⟩ := not_imp.mp hb
    rw [expectedScoreE_eq_coe_of_support hq (fun b h => h),
      expectedScoreE_eq_bot hbq hbp, klDivergenceE_eq_top hq hbq hbp]
    exact EReal.coe_sub_bot _

private lemma expectedScoreE_eq_iff {B : ℕ} {q p : Fin B → ℝ} (hq : ∀ b, 0 ≤ q b)
    (hp0 : ∀ b, 0 ≤ p b) (hq1 : ∑ b, q b = 1) (hp1 : ∑ b, p b = 1) :
    expectedScoreE q p = expectedScoreE q q ↔ p = q := by
  constructor
  · intro heq
    by_cases hsup : ∀ b, 0 < q b → 0 < p b
    · rw [expectedScoreE_eq_coe_of_support hq hsup,
        expectedScoreE_eq_coe_of_support hq (fun b h => h)] at heq
      have heqR : expectedScore q p = expectedScore q q := EReal.coe_eq_coe_iff.mp heq
      exact (expectedScore_eq_iff hq hp0 hsup hq1 hp1).mp heqR
    · obtain ⟨b, hb⟩ := not_forall.mp hsup
      obtain ⟨hbq, hbp⟩ := not_imp.mp hb
      rw [expectedScoreE_eq_bot hbq hbp,
        expectedScoreE_eq_coe_of_support hq (fun b h => h)] at heq
      exact absurd heq (EReal.bot_ne_coe _)
  · intro heq
    rw [heq]

private lemma klDivergenceE_nonneg {B : ℕ} {q p : Fin B → ℝ} (hq : ∀ b, 0 ≤ q b)
    (hp0 : ∀ b, 0 ≤ p b) (hq1 : ∑ b, q b = 1) (hp1 : ∑ b, p b = 1) :
    (0 : EReal) ≤ klDivergenceE q p := by
  by_cases hsup : ∀ b, 0 < q b → 0 < p b
  · rw [klDivergenceE_eq_coe_of_support hq hsup, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact klDivergence_nonneg hq hp0 hsup hq1 hp1
  · obtain ⟨b, hb⟩ := not_forall.mp hsup
    obtain ⟨hbq, hbp⟩ := not_imp.mp hb
    rw [klDivergenceE_eq_top hq hbq hbp]
    exact le_top

private lemma sum_log_div_le {J : ℕ} (hJ : 0 < J) {x : Fin J → ℝ}
    (hx : ∀ j, 0 < x j) :
    (∑ j, Real.log (x j)) / (J : ℝ) ≤ Real.log ((∑ j, x j) / (J : ℝ)) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJne : (J : ℝ) ≠ 0 := ne_of_gt hJpos
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin J)), (0 : ℝ) ≤ 1 / (J : ℝ) :=
    fun _ _ => div_nonneg zero_le_one hJpos.le
  have hw1 : ∑ _j ∈ (Finset.univ : Finset (Fin J)), (1 / (J : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hJne]
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin J)), x j ∈ Set.Ioi (0 : ℝ) :=
    fun j _ => hx j
  have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum hw0 hw1 hmem
  have hdiv : ∀ S : ℝ, (1 / (J : ℝ)) * S = S / (J : ℝ) := fun S => by
    rw [eq_comm, div_eq_mul_one_div, mul_comm]
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  simp only [hdiv] at h
  exact h

private lemma elog_mean_le {J : ℕ} (hJ : 0 < J) {x : Fin J → ℝ} :
    (∑ j, elog (x j)) / ((J : ℝ) : EReal) ≤ elog ((∑ j, x j) / (J : ℝ)) := by
  by_cases hall : ∀ j, 0 < x j
  · have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    have hSpos : 0 < ∑ j, x j :=
      Finset.sum_pos (fun j _ => hall j) (@Finset.univ_nonempty _ _ ⟨⟨0, hJ⟩⟩)
    have hmpos : 0 < (∑ j, x j) / (J : ℝ) := div_pos hSpos hJpos
    have hsum : ∑ j, elog (x j) = ((∑ j, Real.log (x j) : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ => elog_of_pos (hall j)
    rw [hsum, elog_of_pos hmpos, ← EReal.coe_div, EReal.coe_le_coe_iff]
    exact sum_log_div_le hJ hall
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    have hbot : ∑ j, elog (x j) = ⊥ :=
      ereal_sum_eq_bot Finset.univ _ ⟨j, Finset.mem_univ j, elog_of_nonpos hj⟩
    rw [hbot, EReal.bot_div_of_pos_ne_top (ereal_coe_pos hJ) (EReal.coe_ne_top _)]
    exact bot_le

private lemma linearPool_pos {B J : ℕ} (hJ : 0 < J) {ps : Fin J → Fin B → ℝ}
    (hps : ∀ j b, 0 ≤ ps j b) {o : Fin B} (hex : ∃ j, 0 < ps j o) :
    0 < linearPool ps o := by
  unfold linearPool
  apply div_pos _ (Nat.cast_pos.mpr hJ)
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun j _ => hps j o) ⟨j, Finset.mem_univ j, hj⟩

private lemma elog_linearPool_eq_bot_iff {B J : ℕ} (hJ : 0 < J) {ps : Fin J → Fin B → ℝ}
    (hps : ∀ j b, 0 ≤ ps j b) {o : Fin B} :
    elog (linearPool ps o) = ⊥ ↔ ∀ j, ps j o = 0 := by
  rw [elog_eq_bot_iff]
  unfold linearPool
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin J)), 0 ≤ ps j o := fun j _ => hps j o
  constructor
  · intro hneg j
    have hle : (∑ j, ps j o) / (J : ℝ) ≤ 0 := le_of_not_gt hneg
    have hnn : 0 ≤ (∑ j, ps j o) / (J : ℝ) :=
      div_nonneg (Finset.sum_nonneg hnonneg) hJpos.le
    have heq : (∑ j, ps j o) / (J : ℝ) = 0 := le_antisymm hle hnn
    have hS : ∑ j, ps j o = 0 := by
      rcases div_eq_zero_iff.mp heq with h | h
      · exact h
      · exact absurd h (ne_of_gt hJpos)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hS j (Finset.mem_univ j)
  · intro hall
    have hS : ∑ j, ps j o = 0 := Finset.sum_eq_zero fun j _ => hall j
    rw [hS, zero_div]
    exact lt_irrefl 0

private lemma avg_pool_le {n J : ℕ} (hn : 0 < n) (hJ : 0 < J) {e : Fin n → Fin J → ℝ}
    (he : ∀ i j, 0 < e i j) :
    (∑ j, (∑ i, Real.log (e i j)) / (n : ℝ)) / (J : ℝ)
      ≤ (∑ i, Real.log ((∑ j, e i j) / (J : ℝ))) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hper : ∀ i, (∑ j, Real.log (e i j)) / (J : ℝ)
      ≤ Real.log ((∑ j, e i j) / (J : ℝ)) := fun i => sum_log_div_le hJ (fun j => he i j)
  have hrewrite : (∑ j, (∑ i, Real.log (e i j)) / (n : ℝ)) / (J : ℝ)
      = (∑ i, (∑ j, Real.log (e i j)) / (J : ℝ)) / (n : ℝ) := by
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div,
      mul_comm (n : ℝ) (J : ℝ)]
  rw [hrewrite, div_le_div_iff_of_pos_right hnpos]
  exact Finset.sum_le_sum fun i _ => hper i

private lemma avgScoreE_pool_le {B n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {fs : Fin n → Fin J → Fin B → ℝ} (hfs : ∀ i j b, 0 ≤ fs i j b)
    {os : Fin n → Fin B} :
    (∑ j, avgScoreE (fun i => fs i j) os) / ((J : ℝ) : EReal)
      ≤ avgScoreE (fun i => linearPool (fs i)) os := by
  by_cases hall : ∀ i j, 0 < fs i j (os i)
  · have havg : ∀ j, avgScoreE (fun i => fs i j) os
        = ((((∑ i, Real.log (fs i j (os i))) / (n : ℝ)) : ℝ) : EReal) := by
      intro j
      unfold avgScoreE
      have hsum : ∑ i, elog ((fun i => fs i j) i (os i))
          = ((∑ i, Real.log (fs i j (os i)) : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        exact Finset.sum_congr rfl fun i _ => elog_of_pos (hall i j)
      rw [hsum, ← EReal.coe_div]
    have hpool : ∀ i, 0 < linearPool (fs i) (os i) :=
      fun i => linearPool_pos hJ (fun j b => hfs i j b) ⟨⟨0, hJ⟩, hall i ⟨0, hJ⟩⟩
    have hRHS : avgScoreE (fun i => linearPool (fs i)) os
        = ((((∑ i, Real.log (linearPool (fs i) (os i))) / (n : ℝ)) : ℝ) : EReal) := by
      unfold avgScoreE
      have hsum : ∑ i, elog ((fun i => linearPool (fs i)) i (os i))
          = ((∑ i, Real.log (linearPool (fs i) (os i)) : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        exact Finset.sum_congr rfl fun i _ => elog_of_pos (hpool i)
      rw [hsum, ← EReal.coe_div]
    have hLHS : (∑ j, avgScoreE (fun i => fs i j) os) / ((J : ℝ) : EReal)
        = (((((∑ j, (∑ i, Real.log (fs i j (os i))) / (n : ℝ)) / (J : ℝ)) : ℝ)) : EReal) := by
      simp only [havg, ← EReal.coe_finsetSum, ← EReal.coe_div]
    rw [hLHS, hRHS, EReal.coe_le_coe_iff]
    exact avg_pool_le hn hJ (fun i j => hall i j)
  · obtain ⟨i0, hi0⟩ := not_forall.mp hall
    obtain ⟨j0, hj0⟩ := not_forall.mp hi0
    have hS : ∑ i, elog ((fun i => fs i j0) i (os i)) = ⊥ :=
      ereal_sum_eq_bot Finset.univ _
        ⟨i0, Finset.mem_univ i0, elog_of_nonpos hj0⟩
    have hA : avgScoreE (fun i => fs i j0) os = ⊥ := by
      unfold avgScoreE
      rw [hS, EReal.bot_div_of_pos_ne_top (ereal_coe_pos hn) (EReal.coe_ne_top _)]
    have hsum : ∑ j, avgScoreE (fun i => fs i j) os = ⊥ :=
      ereal_sum_eq_bot Finset.univ _ ⟨j0, Finset.mem_univ j0, hA⟩
    rw [hsum, EReal.bot_div_of_pos_ne_top (ereal_coe_pos hJ) (EReal.coe_ne_top _)]
    exact bot_le

/-- **Strict propriety of the binned logarithmic score and the linear-pool advantage.**
Let forecasts be probability vectors over `B ≥ 1` bins. For a forecast `p` with the
support condition `∀ b, 0 < q b → 0 < p b`, the `Real`-valued expected score falls
short of the expected score of `q` itself by exactly `KL(q ‖ p) ≥ 0`, so `p = q`
is the unique maximizer among such forecasts. Over all nonnegative normalized
forecasts `pAll`, the `EReal`-valued expected score and KL divergence satisfy the
same shortfall identity, nonnegativity and unique-maximizer equivalence. For an ensemble of
`J ≥ 1` forecasts and every outcome `o`, the extended log score of the linear pool
is at least the mean of its members' extended log scores, the pool stays positive
whenever any member does, the pool scores `-∞` exactly when all members assign
zero probability, and over `n ≥ 1` occasions the pool's extended average score is
at least the mean of its members' extended average scores.

Source: M. A. Johansson et al., Proc. Natl. Acad. Sci. USA 116 (2019),
"An open challenge to advance probabilistic forecasting for dengue epidemics",
Materials and Methods ("Evaluation") and Results,
https://doi.org/10.1073/pnas.1909865116. -/
public theorem binnedLogScore_propriety_ensembleAdvantage
    {B : ℕ} (hB : 0 < B)
    {J : ℕ} (hJ : 0 < J)
    {n : ℕ} (hn : 0 < n)
    (q : Fin B → ℝ) (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1)
    (p : Fin B → ℝ) (hp0 : ∀ b, 0 ≤ p b)
    (hpq : ∀ b, 0 < q b → 0 < p b) (hp1 : ∑ b, p b = 1)
    (pAll : Fin B → ℝ) (hpAll0 : ∀ b, 0 ≤ pAll b) (hpAll1 : ∑ b, pAll b = 1)
    (ps : Fin J → Fin B → ℝ) (hps : ∀ j b, 0 ≤ ps j b) (hps1 : ∀ j, ∑ b, ps j b = 1)
    (fs : Fin n → Fin J → Fin B → ℝ) (hfs : ∀ i j b, 0 ≤ fs i j b)
    (hfs1 : ∀ i j, ∑ b, fs i j b = 1)
    (o : Fin B) (os : Fin n → Fin B) :
    (expectedScore q q - expectedScore q p = klDivergence q p)
      ∧ (expectedScore q p = expectedScore q q ↔ p = q)
      ∧ 0 ≤ klDivergence q p
      ∧ (expectedScoreE q q - expectedScoreE q pAll = klDivergenceE q pAll)
      ∧ (expectedScoreE q pAll = expectedScoreE q q ↔ pAll = q)
      ∧ (0 : EReal) ≤ klDivergenceE q pAll
      ∧ ((∑ j, elog (ps j o)) / ((J : ℝ) : EReal) ≤ elog (linearPool ps o))
      ∧ ((∃ j, 0 < ps j o) → 0 < linearPool ps o)
      ∧ (elog (linearPool ps o) = (⊥ : EReal) ↔ ∀ j, ps j o = 0)
      ∧ ((∑ j, avgScoreE (fun i => fs i j) os) / ((J : ℝ) : EReal)
          ≤ avgScoreE (fun i => linearPool (fs i)) os)
    := by
  have _ := hB
  have _ := hps1
  have _ := hfs1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact expectedScore_sub_expectedScore hq hpq
  · exact expectedScore_eq_iff hq hp0 hpq hq1 hp1
  · exact klDivergence_nonneg hq hp0 hpq hq1 hp1
  · exact expectedScoreE_sub_expectedScoreE hq
  · exact expectedScoreE_eq_iff hq hpAll0 hq1 hpAll1
  · exact klDivergenceE_nonneg hq hpAll0 hq1 hpAll1
  · exact elog_mean_le hJ
  · exact linearPool_pos hJ (fun j b => hps j b)
  · exact elog_linearPool_eq_bot_iff hJ (fun j b => hps j b)
  · exact avgScoreE_pool_le hn hJ (fun i j b => hfs i j b)

end WantedExt.Biology.BinnedLogScoreWanted
