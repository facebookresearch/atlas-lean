/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.BinnedLogScore

/-!
# Tests for the binned logarithmic score

Concrete checks of strict propriety of the binned logarithmic score and of the
linear-pool advantage on two-bin, two-member, two-occasion instances.
-/

namespace DomainsTest.Biology.BinnedLogScore

open WantedExt.Biology.BinnedLogScoreWanted

private noncomputable def q : Fin 2 → ℝ := ![1/4, 3/4]

private lemma hq : ∀ b, 0 ≤ q b := by
  rw [Fin.forall_fin_two]
  constructor <;> simp only [q] <;> norm_num

private lemma hq1 : ∑ b, q b = 1 := by
  rw [Fin.sum_univ_two]
  simp only [q]
  norm_num

private noncomputable def p : Fin 2 → ℝ := ![1/2, 1/2]

private lemma hp0 : ∀ b, 0 ≤ p b := by
  rw [Fin.forall_fin_two]
  constructor <;> simp only [p] <;> norm_num

private lemma hp1 : ∑ b, p b = 1 := by
  rw [Fin.sum_univ_two]
  simp only [p]
  norm_num

private lemma hpq : ∀ b, 0 < q b → 0 < p b := by
  rw [Fin.forall_fin_two]
  constructor
  · intro _
    simp only [p]
    norm_num
  · intro _
    simp only [p]
    norm_num

private noncomputable def pBad : Fin 2 → ℝ := ![1, 0]

private lemma hpBad0 : ∀ b, 0 ≤ pBad b := by
  rw [Fin.forall_fin_two]
  constructor <;> simp only [pBad] <;> norm_num

private lemma hpBad1 : ∑ b, pBad b = 1 := by
  rw [Fin.sum_univ_two]
  simp only [pBad]
  norm_num

private lemma pne_q : p ≠ q := by
  intro h
  have h0 := congrFun h 0
  have e1 : p 0 = 1/2 := rfl
  have e2 : q 0 = 1/4 := rfl
  rw [e1, e2] at h0
  norm_num at h0

private lemma pneBad_q : pBad ≠ q := by
  intro h
  have h0 := congrFun h 0
  have e1 : pBad 0 = 1 := rfl
  have e2 : q 0 = 1/4 := rfl
  rw [e1, e2] at h0
  norm_num at h0

private noncomputable def ps : Fin 2 → Fin 2 → ℝ := ![![1/2, 1/2], ![1, 0]]

private lemma hps : ∀ j b, 0 ≤ ps j b := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> simp only [ps] <;> norm_num

private lemma hps1 : ∀ j, ∑ b, ps j b = 1 := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.sum_univ_two] <;> simp only [ps] <;> norm_num

private noncomputable def ps0 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 0]]

private lemma hps0 : ∀ j b, 0 ≤ ps0 j b := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> simp only [ps0] <;> norm_num

private lemma hps01 : ∀ j, ∑ b, ps0 j b = 1 := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.sum_univ_two] <;> simp only [ps0] <;> norm_num

private noncomputable def fs : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![1/2, 1/2], ![1, 0]], ![![1/4, 3/4], ![3/4, 1/4]]]

private lemma hfs : ∀ i j b, 0 ≤ fs i j b := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> rw [Fin.forall_fin_two] <;>
    constructor <;> simp only [fs] <;> norm_num

private lemma hfs1 : ∀ i j, ∑ b, fs i j b = 1 := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> rw [Fin.sum_univ_two] <;>
    simp only [fs] <;> norm_num

private noncomputable def fsPos : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![1/2, 1/2], ![1/4, 3/4]], ![![1/4, 3/4], ![3/4, 1/4]]]

private lemma hfsPos : ∀ i j b, 0 ≤ fsPos i j b := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> rw [Fin.forall_fin_two] <;>
    constructor <;> simp only [fsPos] <;> norm_num

private lemma hfsPos1 : ∀ i j, ∑ b, fsPos i j b = 1 := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> rw [Fin.sum_univ_two] <;>
    simp only [fsPos] <;> norm_num

private def os : Fin 2 → Fin 2 := ![1, 0]

private lemma inst_qp_p :
    (expectedScore q q - expectedScore q p = klDivergence q p)
      ∧ (expectedScore q p = expectedScore q q ↔ p = q)
      ∧ 0 ≤ klDivergence q p
      ∧ (expectedScoreE q q - expectedScoreE q p = klDivergenceE q p)
      ∧ (expectedScoreE q p = expectedScoreE q q ↔ p = q)
      ∧ (0 : EReal) ≤ klDivergenceE q p
      ∧ ((∑ j, elog (ps j 0)) / (((2 : ℕ) : ℝ) : EReal) ≤ elog (linearPool ps 0))
      ∧ ((∃ j, 0 < ps j 0) → 0 < linearPool ps 0)
      ∧ (elog (linearPool ps 0) = (⊥ : EReal) ↔ ∀ j, ps j 0 = 0)
      ∧ ((∑ j, avgScoreE (fun i => fs i j) os) / (((2 : ℕ) : ℝ) : EReal)
          ≤ avgScoreE (fun i => linearPool (fs i)) os) :=
  binnedLogScore_propriety_ensembleAdvantage (B := 2) (J := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num) q hq hq1 p hp0 hpq hp1 p hp0 hp1 ps hps hps1 fs hfs
    hfs1 0 os

private lemma inst_qp_bad :
    (expectedScore q q - expectedScore q p = klDivergence q p)
      ∧ (expectedScore q p = expectedScore q q ↔ p = q)
      ∧ 0 ≤ klDivergence q p
      ∧ (expectedScoreE q q - expectedScoreE q pBad = klDivergenceE q pBad)
      ∧ (expectedScoreE q pBad = expectedScoreE q q ↔ pBad = q)
      ∧ (0 : EReal) ≤ klDivergenceE q pBad
      ∧ ((∑ j, elog (ps j 1)) / (((2 : ℕ) : ℝ) : EReal) ≤ elog (linearPool ps 1))
      ∧ ((∃ j, 0 < ps j 1) → 0 < linearPool ps 1)
      ∧ (elog (linearPool ps 1) = (⊥ : EReal) ↔ ∀ j, ps j 1 = 0)
      ∧ ((∑ j, avgScoreE (fun i => fs i j) os) / (((2 : ℕ) : ℝ) : EReal)
          ≤ avgScoreE (fun i => linearPool (fs i)) os) :=
  binnedLogScore_propriety_ensembleAdvantage (B := 2) (J := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num) q hq hq1 p hp0 hpq hp1 pBad hpBad0 hpBad1 ps hps hps1
    fs hfs hfs1 1 os

private lemma inst_qq :
    (expectedScore q q - expectedScore q q = klDivergence q q)
      ∧ (expectedScore q q = expectedScore q q ↔ q = q)
      ∧ 0 ≤ klDivergence q q
      ∧ (expectedScoreE q q - expectedScoreE q q = klDivergenceE q q)
      ∧ (expectedScoreE q q = expectedScoreE q q ↔ q = q)
      ∧ (0 : EReal) ≤ klDivergenceE q q
      ∧ ((∑ j, elog (ps j 0)) / (((2 : ℕ) : ℝ) : EReal) ≤ elog (linearPool ps 0))
      ∧ ((∃ j, 0 < ps j 0) → 0 < linearPool ps 0)
      ∧ (elog (linearPool ps 0) = (⊥ : EReal) ↔ ∀ j, ps j 0 = 0)
      ∧ ((∑ j, avgScoreE (fun i => fs i j) os) / (((2 : ℕ) : ℝ) : EReal)
          ≤ avgScoreE (fun i => linearPool (fs i)) os) :=
  binnedLogScore_propriety_ensembleAdvantage (B := 2) (J := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num) q hq hq1 q hq (fun b h => h) hq1 q hq hq1 ps hps hps1
    fs hfs hfs1 0 os

private lemma inst_ps0 :
    (expectedScore q q - expectedScore q p = klDivergence q p)
      ∧ (expectedScore q p = expectedScore q q ↔ p = q)
      ∧ 0 ≤ klDivergence q p
      ∧ (expectedScoreE q q - expectedScoreE q p = klDivergenceE q p)
      ∧ (expectedScoreE q p = expectedScoreE q q ↔ p = q)
      ∧ (0 : EReal) ≤ klDivergenceE q p
      ∧ ((∑ j, elog (ps0 j 1)) / (((2 : ℕ) : ℝ) : EReal) ≤ elog (linearPool ps0 1))
      ∧ ((∃ j, 0 < ps0 j 1) → 0 < linearPool ps0 1)
      ∧ (elog (linearPool ps0 1) = (⊥ : EReal) ↔ ∀ j, ps0 j 1 = 0)
      ∧ ((∑ j, avgScoreE (fun i => fs i j) os) / (((2 : ℕ) : ℝ) : EReal)
          ≤ avgScoreE (fun i => linearPool (fs i)) os) :=
  binnedLogScore_propriety_ensembleAdvantage (B := 2) (J := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num) q hq hq1 p hp0 hpq hp1 p hp0 hp1 ps0 hps0 hps01 fs hfs
    hfs1 1 os

private lemma inst_fsPos :
    (expectedScore q q - expectedScore q p = klDivergence q p)
      ∧ (expectedScore q p = expectedScore q q ↔ p = q)
      ∧ 0 ≤ klDivergence q p
      ∧ (expectedScoreE q q - expectedScoreE q p = klDivergenceE q p)
      ∧ (expectedScoreE q p = expectedScoreE q q ↔ p = q)
      ∧ (0 : EReal) ≤ klDivergenceE q p
      ∧ ((∑ j, elog (ps j 0)) / (((2 : ℕ) : ℝ) : EReal) ≤ elog (linearPool ps 0))
      ∧ ((∃ j, 0 < ps j 0) → 0 < linearPool ps 0)
      ∧ (elog (linearPool ps 0) = (⊥ : EReal) ↔ ∀ j, ps j 0 = 0)
      ∧ ((∑ j, avgScoreE (fun i => fsPos i j) os) / (((2 : ℕ) : ℝ) : EReal)
          ≤ avgScoreE (fun i => linearPool (fsPos i)) os) :=
  binnedLogScore_propriety_ensembleAdvantage (B := 2) (J := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num) q hq hq1 p hp0 hpq hp1 p hp0 hp1 ps hps hps1 fsPos
    hfsPos hfsPos1 0 os

example : expectedScore q p < expectedScore q q := by
  obtain ⟨c1, c2, c3, _, _, _, _, _, _, _⟩ := inst_qp_p
  have hnonneg : 0 ≤ expectedScore q q - expectedScore q p := by
    rw [c1]
    exact c3
  have hle : expectedScore q p ≤ expectedScore q q := sub_nonneg.mp hnonneg
  have hne : expectedScore q p ≠ expectedScore q q := fun heq => pne_q (c2.mp heq)
  exact lt_of_le_of_ne hle hne

example : 0 ≤ klDivergence q p := by
  obtain ⟨_, _, c3, _, _, _, _, _, _, _⟩ := inst_qp_p
  exact c3

example : klDivergence q q = 0 := by
  obtain ⟨c1, _, _, _, _, _, _, _, _, _⟩ := inst_qq
  rw [sub_self] at c1
  exact c1.symm

example : klDivergence q p ≠ 0 := by
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _⟩ := inst_qp_p
  intro hz
  have hsub : expectedScore q q - expectedScore q p = 0 := c1.trans hz
  have heq : expectedScore q q = expectedScore q p := sub_eq_zero.mp hsub
  exact pne_q (c2.mp heq.symm)

example : expectedScoreE q p ≠ expectedScoreE q q := by
  obtain ⟨_, _, _, _, c5, _, _, _, _, _⟩ := inst_qp_p
  intro heq
  exact pne_q (c5.mp heq)

example : expectedScoreE q pBad ≠ expectedScoreE q q := by
  obtain ⟨_, _, _, _, c5, _, _, _, _, _⟩ := inst_qp_bad
  intro heq
  exact pneBad_q (c5.mp heq)

example : (0 : EReal) ≤ klDivergenceE q pBad := by
  obtain ⟨_, _, _, _, _, c6, _, _, _, _⟩ := inst_qp_bad
  exact c6

example : expectedScoreE q q - expectedScoreE q pBad = klDivergenceE q pBad := by
  obtain ⟨_, _, _, c4, _, _, _, _, _, _⟩ := inst_qp_bad
  exact c4

example : (∑ j, elog (ps j 0)) / (((2 : ℕ) : ℝ) : EReal) ≤ elog (linearPool ps 0) := by
  obtain ⟨_, _, _, _, _, _, c7, _, _, _⟩ := inst_qp_p
  exact c7

example : (∑ j, elog (ps j 1)) / (((2 : ℕ) : ℝ) : EReal) ≤ elog (linearPool ps 1) := by
  obtain ⟨_, _, _, _, _, _, c7, _, _, _⟩ := inst_qp_bad
  exact c7

example : 0 < linearPool ps 1 := by
  obtain ⟨_, _, _, _, _, _, _, c8, _, _⟩ := inst_qp_bad
  refine c8 ⟨0, ?_⟩
  simp only [ps]
  norm_num

example : elog (linearPool ps 1) ≠ ⊥ := by
  obtain ⟨_, _, _, _, _, _, _, _, c9, _⟩ := inst_qp_bad
  intro hcon
  have hall := c9.mp hcon
  have h0 := hall 0
  have hval : ps 0 1 = 1/2 := rfl
  rw [hval] at h0
  norm_num at h0

example : elog (linearPool ps0 1) = ⊥ := by
  obtain ⟨_, _, _, _, _, _, _, _, c9, _⟩ := inst_ps0
  apply c9.mpr
  rw [Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

example : (∑ j, avgScoreE (fun i => fs i j) os) / (((2 : ℕ) : ℝ) : EReal)
    ≤ avgScoreE (fun i => linearPool (fs i)) os := by
  obtain ⟨_, _, _, _, _, _, _, _, _, c10⟩ := inst_qp_p
  exact c10

example : (∑ j, avgScoreE (fun i => fsPos i j) os) / (((2 : ℕ) : ℝ) : EReal)
    ≤ avgScoreE (fun i => linearPool (fsPos i)) os := by
  obtain ⟨_, _, _, _, _, _, _, _, _, c10⟩ := inst_fsPos
  exact c10

example : avgScoreE (fun i => fsPos i 0) os ≠ ⊥ := by
  unfold avgScoreE
  rw [Fin.sum_univ_two]
  have h00 : (fun i => fsPos i 0) 0 (os 0) = 1/2 := rfl
  have h10 : (fun i => fsPos i 0) 1 (os 1) = 1/4 := rfl
  rw [h00, h10]
  unfold elog
  rw [ite_eq_left (by norm_num : (0:ℝ) < 1/2), ite_eq_left (by norm_num : (0:ℝ) < 1/4)]
  rw [← EReal.coe_add, ← EReal.coe_div]
  exact EReal.coe_ne_bot _

end DomainsTest.Biology.BinnedLogScore
