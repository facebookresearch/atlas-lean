/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1063.lean` (google-deepmind/formal-conjectures, commit
677f89635b9c20f7bf624e60ab8f5aef6d8d6672):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1063
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.NumberTheory.ErdosProblem1063MonierBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.PrimeNumberTheorem

@[expose] public section

open Filter
open scoped Nat Topology

namespace MathlibExt.NumberTheory.ErdosProblem1063Wanted

/-! Source record `FC-ErdosProblem1063`, ported from FormalConjectures
`ErdosProblems/1063.lean` (`noncomputable def n`, `theorem
erdos_1063.variants.exists_exception`, `small_values`,
`monier_upper_bound`, `cambie_upper_bound`, `exp_upper_bound`) and checked
against erdosproblems.com/1063. The vacuous `better_upper` claim (an
`answer` placeholder function as a term) is skipped. Hypotheses are
universally closed. The TIP conjunction is split into five targets; the
open "Estimate `n_k`" question states no conjectured value and cannot be
a target. Status: resolved true as formalized (erdosproblems.com/1063
records the five listed clauses as settled; the estimation question is
open). -/

/-- The divisibility exception: for all `k ≥ 2` and `n ≥ 2k`, some
`n - i` with `i < k` fails to divide `C(n, k)`. -/
def existsException : Prop :=
  ∀ {n k : ℕ}, 2 ≤ k → 2 * k ≤ n →
    ∃ i < k, ¬ (n - i) ∣ n.choose k

/-- The small values `n_2 = 4`, `n_3 = 6`, `n_4 = 9`, `n_5 = 12`. -/
def smallValues : Prop :=
  n 2 = 4 ∧ n 3 = 6 ∧ n 4 = 9 ∧ n 5 = 12

/-- Cambie's upper bound `n_k ≤ k · lcm(1, …, k - 1)` for every `k ≥ 3`. -/
def cambieBound : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → n k ≤ k * (Finset.Icc 1 (k - 1)).lcm id

/-- The upper bound `n_k ≤ e^((1 + o(1))k)`: for some `f` tending to
`0`, `n_k ≤ e^((1 + f(k))k)` for every `k`. -/
def expBound : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
    ∀ k, (n k : ℝ) ≤ Real.exp ((1 + f k) * k)

private lemma prod_abs_sub_eq_factorial_mul {k i₀ : ℕ} (hi₀ : i₀ < k) :
    ∏ i ∈ (Finset.range k).erase i₀, (if i < i₀ then i₀ - i else i - i₀) =
      i₀ ! * (k - 1 - i₀) ! := by
  have hsplit : (Finset.range k).erase i₀ = Finset.range i₀ ∪ Finset.Ico (i₀ + 1) k := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range i₀) (Finset.Ico (i₀ + 1) k) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · have h1 : ∏ i ∈ Finset.range i₀, (if i < i₀ then i₀ - i else i - i₀) =
        ∏ i ∈ Finset.range i₀, (i₀ - i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.mem_range.mp hi]
    rw [h1]
    refine Finset.prod_bij (fun i _ => i₀ - 1 - i) ?_ ?_ ?_ ?_ |>.trans
      (Nat.factorial_eq_prod_range_add_one i₀).symm
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
    · intro b hb; simp only [Finset.mem_range] at hb
      exact ⟨i₀ - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; simp only [Finset.mem_range] at hi; omega
  · have h2 : ∏ i ∈ Finset.Ico (i₀ + 1) k, (if i < i₀ then i₀ - i else i - i₀) =
        ∏ i ∈ Finset.Ico (i₀ + 1) k, (i - i₀) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have := (Finset.mem_Ico.mp hi).1
      simp [show ¬ i < i₀ by omega]
    rw [h2]
    refine Finset.prod_bij (fun i _ => i - (i₀ + 1)) ?_ ?_ ?_ ?_ |>.trans
      (Nat.factorial_eq_prod_range_add_one (k - 1 - i₀)).symm
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro b hb; simp only [Finset.mem_range] at hb
      exact ⟨b + (i₀ + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

private lemma prod_range_sub_dvd_lcm_mul_factorial {m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    (∏ i ∈ Finset.range k, (m - i)) ∣ (Finset.range k).lcm (fun i => m - i) * (k - 1) ! := by
  let L := (Finset.range k).lcm (fun i => m - i)
  have hterm_ne : ∀ i ∈ Finset.range k, m - i ≠ 0 := fun i hi => by
    have := Finset.mem_range.mp hi; omega
  have hprod_ne : ∏ i ∈ Finset.range k, (m - i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm_ne
  have hL_ne : L ≠ 0 := by
    intro h0
    have h0' := Finset.lcm_eq_zero_iff.mp h0
    obtain ⟨i, hi, hzi⟩ := h0'
    exact hterm_ne i hi hzi
  have hrhs_ne : L * (k - 1) ! ≠ 0 := mul_ne_zero hL_ne (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_le_iff_dvd hprod_ne hrhs_ne]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_prod hterm_ne, Nat.factorization_mul hL_ne (Nat.factorial_ne_zero _),
      Finsupp.add_apply, finsupp_finset_sum_apply]
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range k)
      (fun i => (m - i).factorization p) ⟨0, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hi₀]
    refine add_le_add ?_ ?_
    · exact (Nat.factorization_le_iff_dvd (hterm_ne i₀ hi₀) hL_ne).mpr (Finset.dvd_lcm hi₀) p
    · let d : ℕ → ℕ := fun i => if i < i₀ then i₀ - i else i - i₀
      have hd_ne : ∀ i ∈ (Finset.range k).erase i₀, d i ≠ 0 := fun i hi => by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        dsimp only [d]; split_ifs <;> omega
      have hle_d : ∀ i ∈ (Finset.range k).erase i₀,
          (m - i).factorization p ≤ (d i).factorization p := by
        intro i hi
        have hi_mem : i ∈ Finset.range k := Finset.mem_of_mem_erase hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have h1 : p ^ (m - i).factorization p ∣ m - i := Nat.ordProj_dvd _ _
        have h2 : p ^ (m - i).factorization p ∣ m - i₀ :=
          (Nat.pow_dvd_pow p (hmax i hi_mem)).trans (Nat.ordProj_dvd _ _)
        have hdvd : p ^ (m - i).factorization p ∣ d i := by
          have hi_lt := Finset.mem_range.mp hi_mem
          have hi₀_lt := Finset.mem_range.mp hi₀
          dsimp only [d]
          split_ifs with hlt
          · have hsub : (m - i) - (m - i₀) = i₀ - i := by omega
            rw [← hsub]; exact Nat.dvd_sub h1 h2
          · have hsub : (m - i₀) - (m - i) = i - i₀ := by omega
            rw [← hsub]; exact Nat.dvd_sub h2 h1
        exact (hp.pow_dvd_iff_le_factorization (hd_ne i hi)).mp hdvd
      calc ∑ i ∈ (Finset.range k).erase i₀, (m - i).factorization p
          ≤ ∑ i ∈ (Finset.range k).erase i₀, (d i).factorization p :=
            Finset.sum_le_sum hle_d
        _ = (∏ i ∈ (Finset.range k).erase i₀, d i).factorization p := by
            rw [Nat.factorization_prod hd_ne, finsupp_finset_sum_apply]
        _ = (i₀ ! * (k - 1 - i₀) !).factorization p := by
            rw [prod_abs_sub_eq_factorial_mul (Finset.mem_range.mp hi₀)]
        _ ≤ ((k - 1) !).factorization p := by
            have hi₀_le : i₀ ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi₀)
            exact (Nat.factorization_le_iff_dvd
              (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
              (Nat.factorial_ne_zero _)).mpr
              (Nat.factorial_mul_factorial_dvd_factorial hi₀_le) p
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/--
Resolved true per erdosproblems.com/1063 (checked 2026-10-22), which records every formalized clause
(the other clauses are not part of this statement): for k ≥ 2 and n ≥ 2k some n - i (i < k)
fails to divide C(n, k) (Erdős and Selfridge; proof in Monier [Mo85]); n_2 = 4, n_3 = 6, n_4 = 9,
n_5 = 12 (listed without attribution); n_k ≤ k! for k ≥ 3 (Monier [Mo85]); and n_k ≤ k·lcm(1, ...,
k-1) ≤ e^((1+o(1))k) for k ≥ 3 (Cambie, recorded on the page). The source's request to estimate n_k
states no conjectured value and has no formal target (see gaps). This target holds: Page: Erdős and
Selfridge noted, with a proof in Monier [Mo85], that for k ≥ 2 and n ≥ 2k at least one n - i with 0
<= i < k fails to divide C(n, k). Source: Monier [Mo85] (divisibility exception and k! bound), per
erdosproblems.com/1063, https://www.erdosproblems.com/1063; Cambie (lcm upper-bound improvement,
comments), per erdosproblems.com/1063, https://www.erdosproblems.com/1063. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1063`.
-/
public theorem existsException_holds : existsException := by
  intro m k hk hm
  by_contra h
  push Not at h
  let L := (Finset.range k).lcm (fun i => m - i)
  have hL_dvd : L ∣ m.choose k := Finset.lcm_dvd fun i hi => h i (Finset.mem_range.mp hi)
  have hchoose_pos : 0 < m.choose k := Nat.choose_pos (by omega)
  have hL_le : L ≤ m.choose k := Nat.le_of_dvd hchoose_pos hL_dvd
  have hdvd : k ! * m.choose k ∣ L * (k - 1) ! := by
    have h0 := prod_range_sub_dvd_lcm_mul_factorial (m := m) (k := k) (by omega) (by omega)
    have hdesc : ∏ i ∈ Finset.range k, (m - i) = k ! * m.choose k := by
      rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    rwa [hdesc] at h0
  have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨i, hi, hi0⟩ := Finset.lcm_eq_zero_iff.mp h0
    have := Finset.mem_range.mp hi
    omega
  have hle : k ! * m.choose k ≤ L * (k - 1) ! :=
    Nat.le_of_dvd (mul_pos hL_pos (Nat.factorial_pos _)) hdvd
  have hfact : k ! = k * (k - 1) ! := (Nat.mul_factorial_pred (by omega)).symm
  rw [hfact, mul_assoc, mul_comm (k - 1)! (m.choose k), ← mul_assoc] at hle
  have hk_le : k * m.choose k ≤ L := Nat.le_of_mul_le_mul_right hle (Nat.factorial_pos _)
  nlinarith

/--
Resolved true per erdosproblems.com/1063 (checked 2026-10-22), which records every formalized clause
(the other clauses are not part of this statement): for k ≥ 2 and n ≥ 2k some n - i (i < k)
fails to divide C(n, k) (Erdős and Selfridge; proof in Monier [Mo85]); n_2 = 4, n_3 = 6, n_4 = 9,
n_5 = 12 (listed without attribution); n_k ≤ k! for k ≥ 3 (Monier [Mo85]); and n_k ≤ k·lcm(1, ...,
k-1) ≤ e^((1+o(1))k) for k ≥ 3 (Cambie, recorded on the page). The source's request to estimate n_k
states no conjectured value and has no formal target (see gaps). This target holds: Page: n_2 = 4,
n_3 = 6, n_4 = 9 and n_5 = 12. Source: Monier [Mo85] (divisibility exception and k! bound), per
erdosproblems.com/1063, https://www.erdosproblems.com/1063; Cambie (lcm upper-bound improvement,
comments), per erdosproblems.com/1063, https://www.erdosproblems.com/1063. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1063`.
-/
public theorem smallValues_holds : smallValues := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem : 4 ∈ {m | 2 * 2 ≤ m ∧ ∃ i0 < 2, ¬ (m - i0) ∣ m.choose 2 ∧
        ∀ i < 2, i ≠ i0 → (m - i) ∣ m.choose 2} := by
      refine ⟨by omega, 0, by omega, by decide, fun i hi hne => ?_⟩
      interval_cases i <;> first | contradiction | decide
    exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨4, hmem⟩ fun m hm => by have := hm.1; omega)
  · have hmem : 6 ∈ {m | 2 * 3 ≤ m ∧ ∃ i0 < 3, ¬ (m - i0) ∣ m.choose 3 ∧
        ∀ i < 3, i ≠ i0 → (m - i) ∣ m.choose 3} := by
      refine ⟨by omega, 0, by omega, by decide, fun i hi hne => ?_⟩
      interval_cases i <;> first | contradiction | decide
    exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨6, hmem⟩ fun m hm => by have := hm.1; omega)
  · have hmem : 9 ∈ {m | 2 * 4 ≤ m ∧ ∃ i0 < 4, ¬ (m - i0) ∣ m.choose 4 ∧
        ∀ i < 4, i ≠ i0 → (m - i) ∣ m.choose 4} := by
      refine ⟨by omega, 1, by omega, by decide, fun i hi hne => ?_⟩
      interval_cases i <;> first | contradiction | decide
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨9, hmem⟩ fun m hm => ?_)
    by_contra hlt
    have hm8 : m = 8 := by have := hm.1; omega
    subst hm8
    rcases hm with ⟨_, i0, hi0, _, hall⟩
    by_cases h0 : i0 = 0
    · subst h0; exact absurd (hall 2 (by omega) (by omega)) (by decide)
    · exact absurd (hall 0 (by omega) (Ne.symm h0)) (by decide)
  · have hmem : 12 ∈ {m | 2 * 5 ≤ m ∧ ∃ i0 < 5, ¬ (m - i0) ∣ m.choose 5 ∧
        ∀ i < 5, i ≠ i0 → (m - i) ∣ m.choose 5} := by
      refine ⟨by omega, 2, by omega, by decide, fun i hi hne => ?_⟩
      interval_cases i <;> first | contradiction | decide
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨12, hmem⟩ fun m hm => ?_)
    by_contra hlt
    have hcases : m = 10 ∨ m = 11 := by have := hm.1; omega
    rcases hm with ⟨_, i0, hi0, _, hall⟩
    rcases hcases with rfl | rfl
    · by_cases h0 : i0 = 0
      · subst h0; exact absurd (hall 2 (by omega) (by omega)) (by decide)
      · exact absurd (hall 0 (by omega) (Ne.symm h0)) (by decide)
    · by_cases h1 : i0 = 1
      · subst h1; exact absurd (hall 2 (by omega) (by omega)) (by decide)
      · exact absurd (hall 1 (by omega) (Ne.symm h1)) (by decide)

/--
Resolved true per erdosproblems.com/1063 (checked 2026-10-22), which records every formalized clause
(the other clauses are not part of this statement): for k ≥ 2 and n ≥ 2k some n - i (i < k)
fails to divide C(n, k) (Erdős and Selfridge; proof in Monier [Mo85]); n_2 = 4, n_3 = 6, n_4 = 9,
n_5 = 12 (listed without attribution); n_k ≤ k! for k ≥ 3 (Monier [Mo85]); and n_k ≤ k·lcm(1, ...,
k-1) ≤ e^((1+o(1))k) for k ≥ 3 (Cambie, recorded on the page). The source's request to estimate n_k
states no conjectured value and has no formal target (see gaps). This target holds: Page: Cambie
improved this to n_k <= k [2, 3, ..., k-1], the lcm form of cambieBound for k >= 3.
Source: Monier [Mo85] (divisibility exception and k! bound), per erdosproblems.com/1063,
https://www.erdosproblems.com/1063; Cambie (lcm upper-bound improvement, comments), per
erdosproblems.com/1063, https://www.erdosproblems.com/1063. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1063`.
-/
public theorem cambieBound_holds : cambieBound := by
  intro k hk
  let L := (Finset.Icc 1 (k - 1)).lcm id
  let m := k * L
  have hL_ne : L ≠ 0 := by
    intro h0
    obtain ⟨j, hj, hj0⟩ := Finset.lcm_eq_zero_iff.mp h0
    have := (Finset.mem_Icc.mp hj).1
    simp only [id_eq] at hj0
    omega
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
  have h2_le_L : 2 ≤ L :=
    Nat.le_of_dvd hL_pos (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have htwo : 2 * k ≤ m := by
    calc 2 * k = k * 2 := Nat.mul_comm ..
      _ ≤ k * L := Nat.mul_le_mul_left k h2_le_L
  have hdvd_L : ∀ j ∈ Finset.Icc 1 (k - 1), j ∣ L := fun j hj => Finset.dvd_lcm hj
  have hdvd_sub : ∀ j ∈ Finset.Icc 1 (k - 1), j ∣ m - j := fun j hj =>
    Nat.dvd_sub (dvd_mul_of_dvd_right (hdvd_L j hj) k) dvd_rfl
  have hchoose_eq : m.choose k = L * ∏ j ∈ Finset.Icc 1 (k - 1), ((m - j) / j) := by
    have hprod_Icc : ∏ j ∈ Finset.Icc 1 (k - 1), j = (k - 1) ! := by
      refine (Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_).trans
        (Nat.factorial_eq_prod_range_add_one (k - 1)).symm
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro b hb; simp only [Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    have hprod_mul : (k - 1) ! * (L * ∏ j ∈ Finset.Icc 1 (k - 1), ((m - j) / j)) =
        L * ∏ j ∈ Finset.Icc 1 (k - 1), (m - j) := by
      rw [mul_left_comm, ← hprod_Icc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j hj => Nat.mul_div_cancel' (hdvd_sub j hj)
    have hdesc : k ! * m.choose k = m * ∏ j ∈ Finset.Icc 1 (k - 1), (m - j) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      have hsplit : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.prod_insert (by simp), Nat.sub_zero]
    have hfact : k ! = k * (k - 1) ! := (Nat.mul_factorial_pred (by omega)).symm
    have hmul_eq : k ! * m.choose k =
        k ! * (L * ∏ j ∈ Finset.Icc 1 (k - 1), ((m - j) / j)) := by
      rw [hdesc, hfact, mul_assoc, mul_assoc, hprod_mul]
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hmul_eq
  have hdvd_pos : ∀ i < k, i ≠ 0 → (m - i) ∣ m.choose k := by
    intro i hi hi0
    have hi_mem : i ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hchoose_eq, ← Finset.mul_prod_erase _ _ hi_mem]
    refine ⟨(L / i) * ∏ j ∈ (Finset.Icc 1 (k - 1)).erase i, ((m - j) / j), ?_⟩
    have hLi : L = i * (L / i) := (Nat.mul_div_cancel' (hdvd_L i hi_mem)).symm
    have hmi : m - i = i * ((m - i) / i) := (Nat.mul_div_cancel' (hdvd_sub i hi_mem)).symm
    conv_lhs => rw [hLi]
    conv_rhs => rw [hmi]
    ring
  have hnot_dvd0 : ¬ (m - 0) ∣ m.choose k := by
    obtain ⟨i0, hi0, hnot⟩ := existsException_holds (by omega : 2 ≤ k) htwo
    by_cases h0 : i0 = 0
    · subst h0; exact hnot
    · exact absurd (hdvd_pos i0 hi0 h0) hnot
  exact Nat.sInf_le ⟨htwo, 0, by omega, hnot_dvd0, hdvd_pos⟩

private lemma lcm_Icc_le_pow_primeCounting {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 k).lcm id ≤ k ^ Nat.primeCounting k := by
  let P := (Finset.Icc 1 k).filter Nat.Prime
  have hcard : P.card = Nat.primeCounting k := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨⟨_, hpk⟩, hp⟩ => ⟨by omega, hp⟩, fun ⟨hpk, hp⟩ => ⟨⟨hp.one_le, by omega⟩, hp⟩⟩
  have hprod_pos : 0 < ∏ p ∈ P, p ^ Nat.log p k :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hdvd : (Finset.Icc 1 k).lcm id ∣ ∏ p ∈ P, p ^ Nat.log p k := by
    refine Finset.lcm_dvd fun a ha => ?_
    simp only [id_eq]
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hak : a ≤ k := (Finset.mem_Icc.mp ha).2
    rw [← Nat.factorization_le_iff_dvd (by omega) hprod_pos.ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hfa : a.factorization p = 0
      · simp [hfa]
      · have hpa : p ∣ a := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
        have hpk : p ≤ k := (Nat.le_of_dvd (by omega) hpa).trans hak
        have hp_mem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpk⟩, hp⟩
        have hlog : a.factorization p ≤ Nat.log p k :=
          Nat.le_log_of_pow_le hp.one_lt
            ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)).trans hak)
        have hpow_dvd : p ^ a.factorization p ∣ ∏ q ∈ P, q ^ Nat.log q k :=
          (Nat.pow_dvd_pow p hlog).trans (Finset.dvd_prod_of_mem _ hp_mem)
        exact (hp.pow_dvd_iff_le_factorization hprod_pos.ne').mp hpow_dvd
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  calc (Finset.Icc 1 k).lcm id
      ≤ ∏ p ∈ P, p ^ Nat.log p k := Nat.le_of_dvd hprod_pos hdvd
    _ ≤ ∏ _p ∈ P, k := Finset.prod_le_prod fun p _ => Nat.pow_log_le_self p (by omega)
    _ = k ^ P.card := Finset.prod_const k
    _ = k ^ Nat.primeCounting k := by rw [hcard]

/--
Resolved true per erdosproblems.com/1063 (checked 2026-10-22), which records every formalized clause
(the other clauses are not part of this statement): for k ≥ 2 and n ≥ 2k some n - i (i < k)
fails to divide C(n, k) (Erdős and Selfridge; proof in Monier [Mo85]); n_2 = 4, n_3 = 6, n_4 = 9,
n_5 = 12 (listed without attribution); n_k ≤ k! for k ≥ 3 (Monier [Mo85]); and n_k ≤ k·lcm(1, ...,
k-1) ≤ e^((1+o(1))k) for k ≥ 3 (Cambie, recorded on the page). The source's request to estimate n_k
states no conjectured value and has no formal target (see gaps). This target holds: Page: k [2, 3,
..., k-1] <= e^((1+o(1))k), giving expBound. Source: Monier [Mo85] (divisibility exception and k!
bound), per erdosproblems.com/1063, https://www.erdosproblems.com/1063; Cambie (lcm upper-bound
improvement, comments), per erdosproblems.com/1063, https://www.erdosproblems.com/1063. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1063`.
-/
public theorem expBound_holds : expBound := by
  let g : ℕ → ℝ := fun k => ((Nat.primeCounting k : ℝ) + 1) * Real.log k / k - 1
  let f : ℕ → ℝ := fun k =>
    if k < 3 then (if k = 0 then 0 else Real.log (max 1 (n k)) / k - 1) else max 0 (g k)
  refine ⟨f, ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ => (Nat.primeCounting k : ℝ) * Real.log k / k) atTop (𝓝 1) := by
      have hne : ∀ᶠ k : ℕ in atTop, (k : ℝ) / Real.log (k : ℝ) ≠ 0 := by
        filter_upwards [eventually_ge_atTop 2] with k hk
        have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
        exact div_ne_zero (by linarith) (Real.log_pos hk1).ne'
      have hpnt := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
        MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
      refine hpnt.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with k _
      simp only [Pi.div_apply, div_div_eq_mul_div]
    have h2 : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
      exact (h.comp tendsto_natCast_atTop_atTop).congr fun k => by simp
    have hg : Tendsto g atTop (𝓝 0) := by
      have hsum : Tendsto (fun k : ℕ =>
          (Nat.primeCounting k : ℝ) * Real.log k / k + Real.log k / k - 1) atTop (𝓝 0) := by
        simpa using (h1.add h2).sub_const 1
      refine hsum.congr fun k => ?_
      dsimp only [g]
      ring
    have hmax : Tendsto (fun k => max (0 : ℝ) (g k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hg
    refine hmax.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    simp only [f, show ¬ k < 3 by omega, ite_false]
  · intro k
    by_cases hk3 : k < 3
    · by_cases hk0 : k = 0
      · subst hk0
        have hn0 : n 0 = 0 := by
          simp [n]
        simp [hn0, f]
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hmax_pos : (0 : ℝ) < max (1 : ℝ) (n k : ℝ) := by positivity
        have hrew : (1 + f k) * k = Real.log (max (1 : ℝ) (n k : ℝ)) := by
          simp only [f, hk3, ite_true, hk0, ite_false]
          field_simp [hk_pos.ne']
          ring
        rw [hrew, Real.exp_log hmax_pos]
        exact le_max_right 1 (n k : ℝ)
    · have hk_ge : 3 ≤ k := by omega
      have hcambie := cambieBound_holds hk_ge
      have hlcm_mono : (Finset.Icc 1 (k - 1)).lcm id ≤ (Finset.Icc 1 k).lcm id := by
        have hsub : Finset.Icc 1 (k - 1) ⊆ Finset.Icc 1 k :=
          Finset.Icc_subset_Icc_right (Nat.sub_le k 1)
        have hpos : 0 < (Finset.Icc 1 k).lcm id := Nat.pos_of_ne_zero fun h0 => by
          obtain ⟨j, hj, hj0⟩ := Finset.lcm_eq_zero_iff.mp h0
          have := (Finset.mem_Icc.mp hj).1
          simp only [id_eq] at hj0
          omega
        exact Nat.le_of_dvd hpos (Finset.lcm_dvd fun j hj => Finset.dvd_lcm (hsub hj))
      have hpow_le : n k ≤ k ^ (Nat.primeCounting k + 1) := by
        calc n k ≤ k * (Finset.Icc 1 (k - 1)).lcm id := hcambie
          _ ≤ k * (Finset.Icc 1 k).lcm id := Nat.mul_le_mul_left k hlcm_mono
          _ ≤ k * k ^ Nat.primeCounting k :=
              Nat.mul_le_mul_left k (lcm_Icc_le_pow_primeCounting (by omega))
          _ = k ^ (Nat.primeCounting k + 1) := (pow_succ' k _).symm
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hreal : (n k : ℝ) ≤ (k : ℝ) ^ (Nat.primeCounting k + 1) := by exact_mod_cast hpow_le
      have hexp_eq : (k : ℝ) ^ (Nat.primeCounting k + 1) =
          Real.exp (((Nat.primeCounting k : ℝ) + 1) * Real.log k) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk_pos, Nat.cast_add, Nat.cast_one, mul_comm]
      have hexp_le : ((Nat.primeCounting k : ℝ) + 1) * Real.log k ≤ (1 + f k) * k := by
        simp only [f, hk3, ite_false]
        have h1 : g k ≤ max 0 (g k) := le_max_right 0 (g k)
        have h2 : (1 + g k) * k = ((Nat.primeCounting k : ℝ) + 1) * Real.log k := by
          dsimp only [g]
          field_simp [hk_pos.ne']
          ring
        nlinarith
      exact hreal.trans (hexp_eq.le.trans (Real.exp_le_exp.mpr hexp_le))

end MathlibExt.NumberTheory.ErdosProblem1063Wanted
