/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRDrift

/-!
# Recovered half-edges along the annealed SIR chain

Two martingale functions of the annealed chain track the free recovered half-edges.

* `r0Ratio`: the free half-edges of initially recovered vertices, divided by the survival
  product `π₁(j)`, keep their mean (`expect_annKernel_r0Ratio`).
* `zFun`: the free half-edges of vertices recovered since the start, divided by `π₁(j)`, minus
  `(ρ / β) ∑_{i < j} 1 / π₁(i)`, keep their mean (`expect_annKernel_zFun`): in one step a
  firing happens at rate `β · X_I` and recoveries free `ρ · X_I` half-edges in mean, so the
  recovered half-edges grow by `ρ / β` per firing in mean.

Both concentrate at the end of the stopped chain (`expect_stopFinal_r0Ratio_sq_le`,
`expect_stopFinal_zFun_sq_le`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MathlibExt.Combinatorics.PerfectMatching MathlibExt.Probability.AbsorptionLaw
open MathlibExt.Probability.Process.EventJumpHold MathlibExt.Probability.KernelMartingale
open ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ}

/-! ### Second moments with recovery increments -/

-- The free half-edges at vertex `v`.
private def freeAt (s : AnnState d) (v : Fin n) : ℕ := (s.2.filter fun h => h.1 = v).card

/-- The one-step variance of a function that firings move by at most `C` and the recovery of
`v` by at most `b v`. -/
private theorem expect_annKernel_sq_le' {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d}
    (hF : 2 ≤ s.2.card)
    (hW : totalRate (annRate β ρ) s ≠ 0) (g : AnnState d → ℝ) (C : ℝ) (b : Fin n → ℝ)
    (hrec : ∀ v, s.1 v = 1 → |g (Function.update s.1 v 2, s.2) - g s| ≤ b v)
    (hfire : ∀ h ∈ s.2, s.1 h.1 = 1 → ∀ h' ∈ s.2.erase h,
      |g (infectAt s.1 h'.1, erase₂ s.2 h h') - g s| ≤ C) :
    PMF.expect (annKernel hβ hρ s) (fun s' => (g s' - g s) ^ 2) ≤
      (C ^ 2 * (β * freeInf s) + ∑ v ∈ univ.filter (fun v => s.1 v = 1), ρ * b v ^ 2) /
        totalRate (annRate β ρ) s := by
  have hWpos : 0 < totalRate (annRate β ρ) s :=
    lt_of_le_of_ne (sum_nonneg fun e _ => annRate_nonneg hβ hρ e s) (Ne.symm hW)
  have hc1 : (0 : ℝ) < (s.2.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s.2.card := by exact_mod_cast hF
    linarith
  have hsum := sum_annRate_mul (β := β) (ρ := ρ) s (fun s' => (g s' - g s) ^ 2)
  rw [expect_annKernel hW, hsum, div_le_div_iff_of_pos_right hWpos]
  refine add_le_add ?_ (sum_le_sum fun v hv => ?_)
  · calc ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
          β / ((s.2.card : ℝ) - 1) * (g (infectAt s.1 h'.1, erase₂ s.2 h h') - g s) ^ 2
        ≤ ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
          β / ((s.2.card : ℝ) - 1) * C ^ 2 := by
          refine sum_le_sum fun h hh => sum_le_sum fun h' hh' => ?_
          obtain ⟨hhF, hh1⟩ := mem_filter.mp hh
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hβ hc1.le)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfire h hhF hh1 h' hh') 2
      _ = C ^ 2 * (β * freeInf s) := by
          rw [sum_congr rfl fun h hh => by
            rw [sum_const, card_erase_of_mem (mem_filter.mp hh).1, nsmul_eq_mul,
              Nat.cast_sub (by omega), Nat.cast_one]]
          rw [sum_const, nsmul_eq_mul, freeInf]
          field_simp
  · refine mul_le_mul_of_nonneg_left ?_ hρ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hrec v (mem_filter.mp hv).2) 2

/-- The potential `∑_{v not recovered} b v²` drops in mean by the recovery part of the
variance. -/
private theorem expect_annKernel_recPot {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d}
    (hW : totalRate (annRate β ρ) s ≠ 0) (b : Fin n → ℝ) :
    PMF.expect (annKernel hβ hρ s)
        (fun s' => ∑ v ∈ univ.filter (fun v => s'.1 v ≠ 2), b v ^ 2) =
      ∑ v ∈ univ.filter (fun v => s.1 v ≠ 2), b v ^ 2 -
        (∑ v ∈ univ.filter (fun v => s.1 v = 1), ρ * b v ^ 2) / totalRate (annRate β ρ) s := by
  set P : ℝ := ∑ v ∈ univ.filter (fun v => s.1 v ≠ 2), b v ^ 2
  have hsum := sum_annRate_mul (β := β) (ρ := ρ) s
    (fun s' => ∑ v ∈ univ.filter (fun v => s'.1 v ≠ 2), b v ^ 2)
  rw [expect_annKernel hW, hsum]
  have hfire : ∀ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∀ h' ∈ s.2.erase h,
      ∑ v ∈ univ.filter (fun v => infectAt s.1 h'.1 v ≠ 2), b v ^ 2 = P := by
    intro h _ h' _
    refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_filter, mem_univ, true_and, infectAt]
    split_ifs with hi
    · by_cases hv : v = h'.1
      · subst hv; simp [hi]
      · simp [Function.update_of_ne hv]
    · simp
  have hrec : ∀ v ∈ univ.filter (fun v => s.1 v = 1),
      ∑ w ∈ univ.filter (fun w => Function.update s.1 v 2 w ≠ 2), b w ^ 2 = P - b v ^ 2 := by
    intro v hv
    have hv1 := (mem_filter.mp hv).2
    have hvP : v ∈ univ.filter (fun w => s.1 w ≠ 2) := by simp [hv1]
    rw [show P = ∑ w ∈ (univ.filter (fun w => s.1 w ≠ 2)).erase v, b w ^ 2 + b v ^ 2 from
      (sum_erase_add _ _ hvP).symm, add_sub_cancel_right]
    refine sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  dsimp only
  have e1 : ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
      β / ((s.2.card : ℝ) - 1) *
        ∑ v ∈ univ.filter (fun v => infectAt s.1 h'.1 v ≠ 2), b v ^ 2 =
      ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
        β / ((s.2.card : ℝ) - 1) * P :=
    sum_congr rfl fun h hh => sum_congr rfl fun h' hh' => by rw [hfire h hh h' hh']
  have e2 : ∑ j ∈ univ.filter (fun j => s.1 j = 1),
      ρ * ∑ w ∈ univ.filter (fun w => Function.update s.1 j 2 w ≠ 2), b w ^ 2 =
      ∑ j ∈ univ.filter (fun j => s.1 j = 1), ρ * (P - b j ^ 2) :=
    sum_congr rfl fun j hj => by rw [hrec j hj]
  rw [e1, e2]
  have hW' := hW
  have htot : totalRate (annRate β ρ) s =
      ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h, β / ((s.2.card : ℝ) - 1) +
        ∑ v ∈ univ.filter (fun v => s.1 v = 1), ρ := by
    have := sum_annRate_mul (β := β) (ρ := ρ) s (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    exact this
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hW', htot]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- **Second moment along the stopped chain, with recovery increments.** As
`expect_stopFinal_sq_le`, but the recovery of `v` may move `g` by up to `b v`; the bound gains
`∑_{v not recovered at the start} b v²`. -/
private theorem expect_stopFinal_sq_le' (hβ : 0 < β) (hρ : 0 ≤ ρ) {Fmin : ℕ} (hFmin : 1 ≤ Fmin)
    (P : AnnState d → Prop)
    (hP : ∀ s, P s → ∀ s' ∈ (stopKernel hβ.le hρ Fmin s).support, P s')
    (g : AnnState d → ℝ) (C : ℝ) (b : Fin n → ℝ)
    (hmart : ∀ s, P s → ¬ IsStopped Fmin s → PMF.expect (annKernel hβ.le hρ s) g = g s)
    (hrec : ∀ s, P s → ¬ IsStopped Fmin s →
      ∀ v, s.1 v = 1 → |g (Function.update s.1 v 2, s.2) - g s| ≤ b v)
    (hfire : ∀ s, P s → ¬ IsStopped Fmin s → ∀ h ∈ s.2, s.1 h.1 = 1 → ∀ h' ∈ s.2.erase h,
      |g (infectAt s.1 h'.1, erase₂ s.2 h h') - g s| ≤ C)
    (s₀ : AnnState d) (hs₀ : P s₀) :
    PMF.expect (stopFinal hβ.le hρ Fmin s₀) (fun s => (g s - g s₀) ^ 2) ≤
      C ^ 2 * s₀.2.card / 2 + ∑ v ∈ univ.filter (fun v => s₀.1 v ≠ 2), b v ^ 2 := by
  classical
  set c : AnnState d → ℝ := fun s => if IsStopped Fmin s then 0 else
    (C ^ 2 * (β * freeInf s) + ∑ v ∈ univ.filter (fun v => s.1 v = 1), ρ * b v ^ 2) /
      totalRate (annRate β ρ) s
  set Ψ : AnnState d → ℝ := fun s =>
    C ^ 2 * s.2.card / 2 + ∑ v ∈ univ.filter (fun v => s.1 v ≠ 2), b v ^ 2
  have key := expect_sq_sub_add_le (stopKernel hβ.le hρ Fmin) P hP g c Ψ
    (fun s hs => by
      by_cases hst : IsStopped Fmin s
      · simp [stopKernel, hst, PMF.expect_pure]
      · simp only [stopKernel, hst, ite_false]; exact hmart s hs hst)
    (fun s hs => by
      by_cases hst : IsStopped Fmin s
      · simp [stopKernel, hst, PMF.expect_pure, c]
      · simp only [stopKernel, hst, ite_false, c]
        have hF : 2 ≤ s.2.card := by unfold IsStopped at hst; push Not at hst; omega
        exact expect_annKernel_sq_le' hF (totalRate_ne_zero_of_not_stopped hβ hρ hFmin hst) g C
          b (hrec s hs hst) (hfire s hs hst))
    (fun s hs => by
      by_cases hst : IsStopped Fmin s
      · simp [stopKernel, hst, PMF.expect_pure, c, Ψ]
      · simp only [stopKernel, hst, ite_false, c, Ψ]
        have hF : 2 ≤ s.2.card := by unfold IsStopped at hst; push Not at hst; omega
        have hW := totalRate_ne_zero_of_not_stopped hβ hρ hFmin hst
        have h1 : PMF.expect (annKernel hβ.le hρ s) (fun s' => C ^ 2 * (s'.2.card : ℝ) / 2 +
            ∑ v ∈ univ.filter (fun v => s'.1 v ≠ 2), b v ^ 2) =
            C ^ 2 * PMF.expect (annKernel hβ.le hρ s) (fun s' => (s'.2.card : ℝ)) / 2 +
              PMF.expect (annKernel hβ.le hρ s)
                (fun s' => ∑ v ∈ univ.filter (fun v => s'.1 v ≠ 2), b v ^ 2) := by
          rw [PMF.expect_eq_sum, PMF.expect_eq_sum, PMF.expect_eq_sum, mul_sum, sum_div,
            ← sum_add_distrib]
          exact sum_congr rfl fun s' _ => by ring
        rw [h1, expect_annKernel_card hF hW, expect_annKernel_recPot hW]
        have hWpos : 0 < totalRate (annRate β ρ) s :=
          lt_of_le_of_ne (sum_nonneg fun e _ => annRate_nonneg hβ.le hρ e s) (Ne.symm hW)
        rw [add_div]
        field_simp
        ring_nf
        exact le_rfl)
    s₀ hs₀ (annGrade s₀)
  have hΨ : 0 ≤ PMF.expect (iterLaw (stopKernel hβ.le hρ Fmin) (annGrade s₀) s₀) Ψ :=
    PMF.expect_nonneg fun s => by positivity
  have hΨ0 : Ψ s₀ = C ^ 2 * s₀.2.card / 2 + ∑ v ∈ univ.filter (fun v => s₀.1 v ≠ 2), b v ^ 2 :=
    rfl
  unfold stopFinal absorbLaw
  linarith

/-! ### The invariant with the initial states -/

/-- **The invariant of the annealed chain with initial recoveries.** For initial vertex states
`x₀`, an annealed state `(x, F)` satisfies it when it satisfies the invariant of the annealed chain
(`AnnInv`) and `x i = 2` for every vertex `i` with `x₀ i = 2`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def AnnInvR (x₀ : Fin n → Fin 3) (s : AnnState d) : Prop :=
  AnnInv s ∧ ∀ i, x₀ i = 2 → s.1 i = 2

theorem annInvR_start (x₀ : Fin n → Fin 3) : AnnInvR (d := d) x₀ (x₀, univ) :=
  ⟨annInv_start x₀, fun _ h => h⟩

private theorem infectAt_eq_two_iff (x : Fin n → Fin 3) (i w : Fin n) :
    infectAt x i w = 2 ↔ x w = 2 := by
  unfold infectAt
  split_ifs with hi
  · by_cases hw : w = i
    · subst hw; simp [hi]
    · simp [Function.update_of_ne hw]
  · exact Iff.rfl

theorem annInvR_stopKernel {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {Fmin : ℕ} {x₀ : Fin n → Fin 3}
    {s : AnnState d} (hs : AnnInvR x₀ s) {s' : AnnState d}
    (hs' : s' ∈ (stopKernel hβ hρ Fmin s).support) : AnnInvR x₀ s' := by
  refine ⟨annInv_stopKernel hs.1 hs', ?_⟩
  by_cases hst : IsStopped Fmin s
  · simp only [stopKernel, hst, ite_true, PMF.mem_support_pure_iff] at hs'
    rw [hs']; exact hs.2
  · simp only [stopKernel, hst, ite_false] at hs'
    by_cases hW : totalRate (annRate β ρ) s = 0
    · rw [annKernel, jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW,
        PMF.mem_support_pure_iff] at hs'
      rw [hs']; exact hs.2
    · obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
      intro i hi
      rcases e with ⟨h, h'⟩ | j
      · simp only [annSucc]; rw [infectAt_eq_two_iff]; exact hs.2 i hi
      · simp only [annSucc]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; exact hs.2 i hi

private theorem x₀_ne_two_of_infective {x₀ : Fin n → Fin 3} {s : AnnState d} (hs : AnnInvR x₀ s)
    {v : Fin n} (hv : s.1 v = 1) : x₀ v ≠ 2 := fun h => by
  have := hs.2 v h; rw [hv] at this; exact absurd this (by decide)

/-! ### Initially recovered free half-edges -/

/-- **Free half-edges of initially recovered vertices.** For initial vertex states `x₀` and an
annealed state `(x, F)`, the number of half-edges in `F` whose vertex `i` has `x₀ i = 2`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def r0Count (x₀ : Fin n → Fin 3) (s : AnnState d) : ℕ := (s.2.filter fun h => x₀ h.1 = 2).card

private theorem r0Count_fire {x₀ : Fin n → Fin 3} {s : AnnState d} (hs : AnnInvR x₀ s)
    {h h' : HalfEdge d} (hh1 : s.1 h.1 = 1) (hh' : h' ∈ s.2.erase h) :
    (r0Count x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') : ℝ) =
      r0Count x₀ s - (if x₀ h'.1 = 2 then 1 else 0) := by
  have hh0 : x₀ h.1 ≠ 2 := x₀_ne_two_of_infective hs hh1
  unfold r0Count
  simp only [erase₂, filter_erase]
  have hnot : h ∉ s.2.filter fun h => x₀ h.1 = 2 := fun hm => hh0 (mem_filter.mp hm).2
  rw [erase_eq_of_notMem hnot]
  by_cases h2 : x₀ h'.1 = 2
  · have hmem : h' ∈ s.2.filter fun h => x₀ h.1 = 2 := mem_filter.mpr ⟨mem_of_mem_erase hh', h2⟩
    rw [card_erase_of_mem hmem, ite_eq_left h2, Nat.cast_sub (card_pos.mpr ⟨_, hmem⟩),
      Nat.cast_one]
  · have hnm : h' ∉ s.2.filter fun h => x₀ h.1 = 2 := fun hm => h2 (mem_filter.mp hm).2
    rw [erase_eq_of_notMem hnm, ite_eq_right h2, sub_zero]

private theorem sum_partner_r0 {x₀ : Fin n → Fin 3} {s : AnnState d} (hs : AnnInvR x₀ s)
    {h : HalfEdge d} (hh1 : s.1 h.1 = 1) :
    ∑ h' ∈ s.2.erase h, (if x₀ h'.1 = 2 then (1 : ℝ) else 0) = r0Count x₀ s := by
  have hh0 : x₀ h.1 ≠ 2 := x₀_ne_two_of_infective hs hh1
  have hnot : h ∉ s.2.filter fun h => x₀ h.1 = 2 := fun hm => hh0 (mem_filter.mp hm).2
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, r0Count, filter_erase,
    erase_eq_of_notMem hnot]

/-- **Normalized count of free half-edges of initially recovered vertices.** For initial vertex
states `x₀` and an annealed state `s`, the number `r0Count x₀ s` divided by `π_1(j)`
(`survProd X₀ 1 j`), where `X₀` is the number of half-edges and `j = fires s`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def r0Ratio (x₀ : Fin n → Fin 3) (s : AnnState d) : ℝ :=
  r0Count x₀ s / survProd (Fintype.card (HalfEdge d)) 1 (fires s)

private theorem expect_annKernel_r0Ratio {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {x₀ : Fin n → Fin 3}
    {s : AnnState d} (hs : AnnInvR x₀ s) (hF : 3 ≤ s.2.card)
    (hW : totalRate (annRate β ρ) s ≠ 0) :
    PMF.expect (annKernel hβ hρ s) (r0Ratio x₀) = r0Ratio x₀ s := by
  set X₀ := Fintype.card (HalfEdge d)
  set j := fires s
  have hX : (X₀ : ℝ) - 2 * j = s.2.card := fires_cast hs.1
  have hFr : (3 : ℝ) ≤ s.2.card := by exact_mod_cast hF
  have hπ : 0 < survProd X₀ 1 j := survProd_pos (by push_cast; linarith)
  have hπ1 : survProd X₀ 1 (j + 1) = survProd X₀ 1 j * (((s.2.card : ℝ) - 1 - 1) /
      (s.2.card - 1)) := by
    rw [survProd_succ, show (X₀ : ℝ) - 2 * j - 1 = s.2.card - 1 by linarith]
    congr 1
    have hc1 : (s.2.card : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
  rw [expect_annKernel hW, sum_annRate_mul, totalRate_annRate s (by omega)]
  have hfire : ∀ h ∈ s.2.filter (fun h => s.1 h.1 = 1),
      ∑ h' ∈ s.2.erase h, β / ((s.2.card : ℝ) - 1) *
        r0Ratio x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') = β * r0Ratio x₀ s := by
    intro h hh
    obtain ⟨hhF, hh1⟩ := mem_filter.mp hh
    have hrw : ∀ h' ∈ s.2.erase h, r0Ratio x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') =
        ((r0Count x₀ s : ℝ) - (if x₀ h'.1 = 2 then 1 else 0)) / survProd X₀ 1 (j + 1) := by
      intro h' hh'
      rw [r0Ratio, fires_fire hhF hh', r0Count_fire hs hh1 hh']
    rw [sum_congr rfl fun h' hh' => by rw [hrw h' hh'], ← mul_sum, ← sum_div, sum_sub_distrib,
      sum_partner_r0 hs hh1, sum_const, card_erase_of_mem hhF, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, hπ1, r0Ratio]
    have h1 : (s.2.card : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (s.2.card : ℝ) - 1 - 1 ≠ 0 := by linarith
    have h3 : survProd X₀ 1 j ≠ 0 := hπ.ne'
    rw [show survProd (Fintype.card (HalfEdge d)) 1 (fires s) = survProd X₀ 1 j from rfl]
    field_simp
  have hrec : ∀ v ∈ univ.filter (fun v => s.1 v = 1),
      ρ * r0Ratio x₀ (Function.update s.1 v 2, s.2) = ρ * r0Ratio x₀ s := fun _ _ => rfl
  rw [sum_congr rfl hfire, sum_congr rfl hrec, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, freeInf, count]
  have hW' : (β * ((s.2.filter fun h => s.1 h.1 = 1).card : ℝ) +
      ρ * ((univ.filter fun v => s.1 v = 1).card : ℝ)) ≠ 0 := by
    have := hW
    rwa [totalRate_annRate s (by omega), freeInf, count] at this
  rw [div_eq_iff hW']
  ring

private theorem abs_r0Ratio_fire_le {x₀ : Fin n → Fin 3} {s : AnnState d} (hs : AnnInvR x₀ s)
    (J : ℕ)
    (hJ : (1 : ℝ) + 1 < (Fintype.card (HalfEdge d) : ℝ) - 2 * J) (hj : fires s + 1 ≤ J)
    (hX : 4 ≤ s.2.card) {h h' : HalfEdge d} (hhF : h ∈ s.2) (hh1 : s.1 h.1 = 1)
    (hh' : h' ∈ s.2.erase h) :
    |r0Ratio x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') - r0Ratio x₀ s| ≤
      2 / survProd (Fintype.card (HalfEdge d)) 1 J := by
  set X₀ := Fintype.card (HalfEdge d)
  set j := fires s
  have hXr : (X₀ : ℝ) - 2 * j = s.2.card := fires_cast hs.1
  have hX4 : (4 : ℝ) ≤ s.2.card := by exact_mod_cast hX
  have hπ0 : 0 < survProd X₀ 1 j := survProd_pos (by push_cast; linarith)
  have hπJ : 0 < survProd X₀ 1 J := survProd_pos (by exact_mod_cast hJ)
  have hπ1le : survProd X₀ 1 J ≤ survProd X₀ 1 (j + 1) :=
    survProd_antitone (by exact_mod_cast hJ) hj
  have hπ1 : 0 < survProd X₀ 1 (j + 1) := lt_of_lt_of_le hπJ hπ1le
  set w : ℝ := if x₀ h'.1 = 2 then 1 else 0
  have hw0 : 0 ≤ w := by simp only [w]; split_ifs <;> norm_num
  have hw1 : w ≤ 1 := by simp only [w]; split_ifs <;> norm_num
  set a : ℝ := (r0Count x₀ s : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have haX : a ≤ s.2.card := by
    have := card_filter_le s.2 (fun h : HalfEdge d => x₀ h.1 = 2)
    simp only [a, r0Count]
    exact_mod_cast this
  have hc1 : (0 : ℝ) < (s.2.card : ℝ) - 1 := by linarith
  have hΔ : r0Ratio x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') - r0Ratio x₀ s =
      (a / ((s.2.card : ℝ) - 1) - w) / survProd X₀ 1 (j + 1) := by
    rw [r0Ratio, r0Ratio, fires_fire hhF hh', r0Count_fire hs hh1 hh']
    change (a - w) / survProd X₀ 1 (j + 1) - a / survProd X₀ 1 j = _
    have hrel' : survProd X₀ 1 (j + 1) = survProd X₀ 1 j * (((s.2.card : ℝ) - 1 - 1) /
        ((s.2.card : ℝ) - 1)) := by
      rw [survProd_succ, show (X₀ : ℝ) - 2 * j - 1 = s.2.card - 1 by linarith]
      congr 1
      push_cast
      field_simp
    have h1 : survProd X₀ 1 j ≠ 0 := hπ0.ne'
    have h2 : (s.2.card : ℝ) - 1 ≠ 0 := hc1.ne'
    have h3 : (s.2.card : ℝ) - 1 - 1 ≠ 0 := by linarith
    rw [hrel']
    field_simp
    ring
  have hbig : a / ((s.2.card : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hc1]; linarith
  have hnn : 0 ≤ a / ((s.2.card : ℝ) - 1) := div_nonneg ha hc1.le
  rw [hΔ, abs_div, abs_of_pos hπ1, div_le_div_iff₀ hπ1 hπJ]
  have habs : |a / ((s.2.card : ℝ) - 1) - w| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  calc |a / ((s.2.card : ℝ) - 1) - w| * survProd X₀ 1 J ≤ 2 * survProd X₀ 1 J :=
        mul_le_mul_of_nonneg_right habs hπJ.le
    _ ≤ 2 * survProd X₀ 1 (j + 1) := by linarith

private theorem unstopped_facts {x₀ : Fin n → Fin 3} {J m : ℕ}
    (hJ : m + 2 * J ≤ Fintype.card (HalfEdge d)) {s : AnnState d} (hs : AnnInvR x₀ s)
    (hst : ¬ IsStopped (Fintype.card (HalfEdge d) - 2 * J) s) :
    fires s + 1 ≤ J ∧ m ≤ s.2.card := by
  unfold IsStopped at hst
  push Not at hst
  have hc := fires_cast hs.1
  have h1 := hst.1
  have hle : s.2.card ≤ Fintype.card (HalfEdge d) := card_le_univ _
  refine ⟨?_, by omega⟩
  have : (s.2.card : ℝ) > (Fintype.card (HalfEdge d) : ℝ) - 2 * J := by
    have : ((Fintype.card (HalfEdge d) - 2 * J : ℕ) : ℝ) < s.2.card := by exact_mod_cast h1
    rwa [Nat.cast_sub (by omega), Nat.cast_mul] at this
  have : (fires s : ℝ) < J := by linarith
  exact_mod_cast this

-- **The initially recovered free half-edges concentrate.**
theorem expect_stopFinal_r0Ratio_sq_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (x₀ : Fin n → Fin 3) (J : ℕ)
    (hJ : 4 + 2 * J ≤ Fintype.card (HalfEdge d)) (s₀ : AnnState d) (hs₀ : AnnInvR x₀ s₀) :
    PMF.expect (stopFinal hβ.le hρ (Fintype.card (HalfEdge d) - 2 * J) s₀)
        (fun s => (r0Ratio x₀ s - r0Ratio x₀ s₀) ^ 2) ≤
      (2 / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2 * s₀.2.card / 2 := by
  have hJr : (1 : ℝ) + 1 < (Fintype.card (HalfEdge d) : ℝ) - 2 * J := by
    have : ((4 + 2 * J : ℕ) : ℝ) ≤ Fintype.card (HalfEdge d) := by exact_mod_cast hJ
    push_cast at this; linarith
  refine expect_stopFinal_sq_le hβ hρ (by omega) (AnnInvR x₀)
    (fun s hs s' hs' => annInvR_stopKernel hs hs') (r0Ratio x₀) _
    (fun s hs hst => ?_) (fun s hs hst v hv => rfl)
    (fun s hs hst h hhF hh1 h' hh' => ?_) s₀ hs₀
  · obtain ⟨-, hX⟩ := unstopped_facts hJ hs hst
    exact expect_annKernel_r0Ratio hs (by omega)
      (totalRate_ne_zero_of_not_stopped hβ hρ (by omega) hst)
  · obtain ⟨hj, hX⟩ := unstopped_facts hJ hs hst
    exact abs_r0Ratio_fire_le hs J hJr hj hX hhF hh1 hh'

/-! ### Half-edges recovered since the start -/

/-- **Free half-edges of newly recovered vertices.** For initial vertex states `x₀` and an annealed
state `(x, F)`, the number of half-edges in `F` whose vertex `i` has `x i = 2` and `x₀ i ≠ 2`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def rnewCount (x₀ : Fin n → Fin 3) (s : AnnState d) : ℕ :=
  (s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2).card

private theorem rnewCount_fire {x₀ : Fin n → Fin 3} {s : AnnState d} {h h' : HalfEdge d}
    (hh1 : s.1 h.1 = 1) (hh' : h' ∈ s.2.erase h) :
    (rnewCount x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') : ℝ) =
      rnewCount x₀ s - (if s.1 h'.1 = 2 ∧ x₀ h'.1 ≠ 2 then 1 else 0) := by
  unfold rnewCount
  simp only [infectAt_eq_two_iff]
  simp only [erase₂, filter_erase]
  have hnot : h ∉ s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2 := fun hm => by
    have := (mem_filter.mp hm).2.1; rw [hh1] at this; exact absurd this (by decide)
  rw [erase_eq_of_notMem hnot]
  by_cases h2 : s.1 h'.1 = 2 ∧ x₀ h'.1 ≠ 2
  · have hmem : h' ∈ s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2 :=
      mem_filter.mpr ⟨mem_of_mem_erase hh', h2⟩
    rw [card_erase_of_mem hmem, ite_eq_left h2, Nat.cast_sub (card_pos.mpr ⟨_, hmem⟩),
      Nat.cast_one]
  · have hnm : h' ∉ s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2 :=
      fun hm => h2 (mem_filter.mp hm).2
    rw [erase_eq_of_notMem hnm, ite_eq_right h2, sub_zero]

private theorem sum_partner_rnew {x₀ : Fin n → Fin 3} {s : AnnState d} {h : HalfEdge d}
    (hh1 : s.1 h.1 = 1) :
    ∑ h' ∈ s.2.erase h, (if s.1 h'.1 = 2 ∧ x₀ h'.1 ≠ 2 then (1 : ℝ) else 0) =
      rnewCount x₀ s := by
  have hnot : h ∉ s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2 := fun hm => by
    have := (mem_filter.mp hm).2.1; rw [hh1] at this; exact absurd this (by decide)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, rnewCount, filter_erase,
    erase_eq_of_notMem hnot]

private theorem rnewCount_recover {x₀ : Fin n → Fin 3} {s : AnnState d} (hs : AnnInvR x₀ s)
    {v : Fin n} (hv : s.1 v = 1) :
    rnewCount x₀ (Function.update s.1 v 2, s.2) = rnewCount x₀ s + freeAt s v := by
  have hx₀ := x₀_ne_two_of_infective hs hv
  unfold rnewCount freeAt
  rw [← card_union_of_disjoint]
  · congr 1
    ext g
    simp only [mem_filter, mem_union]
    by_cases hg : g.1 = v
    · rw [hg]; simp [hx₀, hv]
    · simp [hg]
  · rw [disjoint_left]
    intro g hg hg'
    have h1 := (mem_filter.mp hg).2.1
    rw [(mem_filter.mp hg').2, hv] at h1
    exact absurd h1 (by decide)

private theorem sum_freeAt_infective (s : AnnState d) :
    ∑ v ∈ univ.filter (fun v => s.1 v = 1), (freeAt s v : ℝ) = freeInf s := by
  rw [freeInf, card_eq_sum_card_fiberwise (f := fun h : HalfEdge d => h.1)
    (t := univ.filter fun v => s.1 v = 1) (fun h hh => by simp [(mem_filter.mp hh).2])]
  push_cast
  refine sum_congr rfl fun v hv => ?_
  unfold freeAt
  rw [filter_filter]
  congr 2
  exact filter_congr fun g _ => ⟨fun h => ⟨by rw [h]; exact (mem_filter.mp hv).2, h⟩, fun h => h.2⟩

private theorem freeAt_le (s : AnnState d) (v : Fin n) : freeAt s v ≤ d v := by
  unfold freeAt
  have h := card_filter_halfEdge (d := d) (fun i => i = v)
  rw [sum_filter, sum_ite_eq' univ v, ite_eq_left (mem_univ v)] at h
  rw [← h]
  exact card_le_card fun g hg => by simp [(mem_filter.mp hg).2]

/-- **Sum of inverse survival products.** For natural numbers `X₀` and `j`, the real number
`∑_{i < j} 1 / π_1(i)`, where `π_1(i) = survProd X₀ 1 i`, with Lean's convention `1 / 0 = 0`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def sumInv (X₀ j : ℕ) : ℝ := ∑ i ∈ range j, 1 / survProd X₀ 1 i

/-- **Normalized and compensated count of newly recovered free half-edges.** For real numbers
`β, ρ`, initial vertex states `x₀` and an annealed state `s`, the number
`rnewCount x₀ s / π_1(j) - (ρ / β) ∑_{i < j} 1 / π_1(i)`, where `π_1 = survProd X₀ 1`, `X₀` is the
number of half-edges and `j = fires s`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def zFun (β ρ : ℝ) (x₀ : Fin n → Fin 3) (s : AnnState d) : ℝ :=
  rnewCount x₀ s / survProd (Fintype.card (HalfEdge d)) 1 (fires s) -
    ρ / β * sumInv (Fintype.card (HalfEdge d)) (fires s)

private theorem expect_annKernel_zFun (hβ : 0 < β) {hρ : 0 ≤ ρ} {x₀ : Fin n → Fin 3}
    {s : AnnState d} (hs : AnnInvR x₀ s) (hF : 3 ≤ s.2.card)
    (hW : totalRate (annRate β ρ) s ≠ 0) :
    PMF.expect (annKernel hβ.le hρ s) (zFun β ρ x₀) = zFun β ρ x₀ s := by
  set X₀ := Fintype.card (HalfEdge d)
  set j := fires s
  set π0 := survProd X₀ 1 j
  set S := sumInv X₀ j
  set r := (rnewCount x₀ s : ℝ)
  have hX : (X₀ : ℝ) - 2 * j = s.2.card := fires_cast hs.1
  have hFr : (3 : ℝ) ≤ s.2.card := by exact_mod_cast hF
  have hπ : 0 < π0 := survProd_pos (by push_cast; linarith)
  have hc1 : (s.2.card : ℝ) - 1 ≠ 0 := by linarith
  have hc2 : (s.2.card : ℝ) - 1 - 1 ≠ 0 := by linarith
  have hπ1 : survProd X₀ 1 (j + 1) = π0 * (((s.2.card : ℝ) - 1 - 1) / (s.2.card - 1)) := by
    rw [survProd_succ, show (X₀ : ℝ) - 2 * j - 1 = s.2.card - 1 by linarith]
    congr 1
    push_cast
    field_simp
  have hS1 : sumInv X₀ (j + 1) = S + 1 / π0 := by rw [sumInv, sum_range_succ]; rfl
  rw [expect_annKernel hW, sum_annRate_mul, totalRate_annRate s (by omega)]
  have hfire : ∀ h ∈ s.2.filter (fun h => s.1 h.1 = 1),
      ∑ h' ∈ s.2.erase h, β / ((s.2.card : ℝ) - 1) *
        zFun β ρ x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') = β * r / π0 - ρ * (S + 1 / π0) := by
    intro h hh
    obtain ⟨hhF, hh1⟩ := mem_filter.mp hh
    have hrw : ∀ h' ∈ s.2.erase h, zFun β ρ x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') =
        (r - (if s.1 h'.1 = 2 ∧ x₀ h'.1 ≠ 2 then 1 else 0)) / survProd X₀ 1 (j + 1) -
          ρ / β * (S + 1 / π0) := by
      intro h' hh'
      rw [zFun, fires_fire hhF hh', rnewCount_fire hh1 hh', hS1]
    rw [sum_congr rfl fun h' hh' => by rw [hrw h' hh'], ← mul_sum, sum_sub_distrib, ← sum_div,
      sum_sub_distrib, sum_partner_rnew hh1, sum_const, sum_const, card_erase_of_mem hhF,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, hπ1]
    field_simp
    ring
  have hrec : ∀ v ∈ univ.filter (fun v => s.1 v = 1),
      ρ * zFun β ρ x₀ (Function.update s.1 v 2, s.2) =
        ρ * (r / π0 - ρ / β * S) + ρ * (freeAt s v / π0) := by
    intro v hv
    rw [zFun, rnewCount_recover hs (mem_filter.mp hv).2]
    change ρ * (((rnewCount x₀ s + freeAt s v : ℕ) : ℝ) / π0 - ρ / β * S) = _
    push_cast
    ring
  rw [sum_congr rfl hfire, sum_congr rfl hrec, sum_add_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_sum, ← sum_div, sum_freeAt_infective, freeInf, count]
  have hW' : (β * ((s.2.filter fun h => s.1 h.1 = 1).card : ℝ) +
      ρ * ((univ.filter fun v => s.1 v = 1).card : ℝ)) ≠ 0 := by
    have := hW
    rwa [totalRate_annRate s (by omega), freeInf, count] at this
  rw [div_eq_iff hW', zFun]
  change _ = (r / π0 - ρ / β * S) * _
  field_simp
  ring

private theorem abs_zFun_fire_le (hβ : 0 < β) (hρ : 0 ≤ ρ) {x₀ : Fin n → Fin 3} {s : AnnState d}
    (hs : AnnInvR x₀ s) (J : ℕ)
    (hJ : (1 : ℝ) + 1 < (Fintype.card (HalfEdge d) : ℝ) - 2 * J) (hj : fires s + 1 ≤ J)
    (hX : 4 ≤ s.2.card) {h h' : HalfEdge d} (hhF : h ∈ s.2) (hh1 : s.1 h.1 = 1)
    (hh' : h' ∈ s.2.erase h) :
    |zFun β ρ x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') - zFun β ρ x₀ s| ≤
      (2 + ρ / β) / survProd (Fintype.card (HalfEdge d)) 1 J := by
  set X₀ := Fintype.card (HalfEdge d)
  set j := fires s
  have hXr : (X₀ : ℝ) - 2 * j = s.2.card := fires_cast hs.1
  have hX4 : (4 : ℝ) ≤ s.2.card := by exact_mod_cast hX
  have hπ0 : 0 < survProd X₀ 1 j := survProd_pos (by push_cast; linarith)
  have hπJ : 0 < survProd X₀ 1 J := survProd_pos (by exact_mod_cast hJ)
  have hπ1le : survProd X₀ 1 J ≤ survProd X₀ 1 (j + 1) :=
    survProd_antitone (by exact_mod_cast hJ) hj
  have hπ0le : survProd X₀ 1 J ≤ survProd X₀ 1 j :=
    survProd_antitone (by exact_mod_cast hJ) (by omega)
  have hπ1 : 0 < survProd X₀ 1 (j + 1) := lt_of_lt_of_le hπJ hπ1le
  set w : ℝ := if s.1 h'.1 = 2 ∧ x₀ h'.1 ≠ 2 then 1 else 0
  have hw0 : 0 ≤ w := by simp only [w]; split_ifs <;> norm_num
  have hw1 : w ≤ 1 := by simp only [w]; split_ifs <;> norm_num
  set a : ℝ := (rnewCount x₀ s : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have haX : a ≤ s.2.card := by
    have := card_filter_le s.2 (fun h : HalfEdge d => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2)
    simp only [a, rnewCount]
    exact_mod_cast this
  have hc1 : (0 : ℝ) < (s.2.card : ℝ) - 1 := by linarith
  have hρβ : 0 ≤ ρ / β := div_nonneg hρ hβ.le
  have hΔ : zFun β ρ x₀ (infectAt s.1 h'.1, erase₂ s.2 h h') - zFun β ρ x₀ s =
      (a / ((s.2.card : ℝ) - 1) - w) / survProd X₀ 1 (j + 1) -
        ρ / β / survProd X₀ 1 j := by
    rw [zFun, zFun, fires_fire hhF hh', rnewCount_fire hh1 hh', sumInv, sum_range_succ]
    change (a - w) / survProd X₀ 1 (j + 1) - ρ / β * (sumInv X₀ j + 1 / survProd X₀ 1 j) -
      (a / survProd X₀ 1 j - ρ / β * sumInv X₀ j) = _
    have hrel' : survProd X₀ 1 (j + 1) = survProd X₀ 1 j * (((s.2.card : ℝ) - 1 - 1) /
        ((s.2.card : ℝ) - 1)) := by
      rw [survProd_succ, show (X₀ : ℝ) - 2 * j - 1 = s.2.card - 1 by linarith]
      congr 1
      push_cast
      field_simp
    have h1 : survProd X₀ 1 j ≠ 0 := hπ0.ne'
    have h2 : (s.2.card : ℝ) - 1 ≠ 0 := hc1.ne'
    have h3 : (s.2.card : ℝ) - 1 - 1 ≠ 0 := by linarith
    rw [hrel']
    field_simp
    ring
  have hbig : a / ((s.2.card : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hc1]; linarith
  have hnn : 0 ≤ a / ((s.2.card : ℝ) - 1) := div_nonneg ha hc1.le
  rw [hΔ]
  have e1 : |(a / ((s.2.card : ℝ) - 1) - w) / survProd X₀ 1 (j + 1)| ≤
      2 / survProd X₀ 1 J := by
    rw [abs_div, abs_of_pos hπ1, div_le_div_iff₀ hπ1 hπJ]
    have habs : |a / ((s.2.card : ℝ) - 1) - w| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |a / ((s.2.card : ℝ) - 1) - w| * survProd X₀ 1 J ≤ 2 * survProd X₀ 1 J :=
          mul_le_mul_of_nonneg_right habs hπJ.le
      _ ≤ 2 * survProd X₀ 1 (j + 1) := by linarith
  have e2 : |ρ / β / survProd X₀ 1 j| ≤ ρ / β / survProd X₀ 1 J := by
    rw [abs_of_nonneg (div_nonneg hρβ hπ0.le)]
    exact div_le_div_of_nonneg_left hρβ hπJ hπ0le
  calc |(a / ((s.2.card : ℝ) - 1) - w) / survProd X₀ 1 (j + 1) - ρ / β / survProd X₀ 1 j|
      ≤ |(a / ((s.2.card : ℝ) - 1) - w) / survProd X₀ 1 (j + 1)| +
          |ρ / β / survProd X₀ 1 j| := abs_sub _ _
    _ ≤ 2 / survProd X₀ 1 J + ρ / β / survProd X₀ 1 J := add_le_add e1 e2
    _ = (2 + ρ / β) / survProd X₀ 1 J := by ring

private theorem abs_zFun_recover_le {x₀ : Fin n → Fin 3} {s : AnnState d} (hs : AnnInvR x₀ s)
    (J : ℕ)
    (hJ : (1 : ℝ) + 1 < (Fintype.card (HalfEdge d) : ℝ) - 2 * J) (hj : fires s ≤ J)
    {v : Fin n} (hv : s.1 v = 1) :
    |zFun β ρ x₀ (Function.update s.1 v 2, s.2) - zFun β ρ x₀ s| ≤
      d v / survProd (Fintype.card (HalfEdge d)) 1 J := by
  set X₀ := Fintype.card (HalfEdge d)
  have hπJ : 0 < survProd X₀ 1 J := survProd_pos (by exact_mod_cast hJ)
  have hπ0le : survProd X₀ 1 J ≤ survProd X₀ 1 (fires s) :=
    survProd_antitone (by exact_mod_cast hJ) hj
  have hπ0 : 0 < survProd X₀ 1 (fires s) := lt_of_lt_of_le hπJ hπ0le
  have hΔ : zFun β ρ x₀ (Function.update s.1 v 2, s.2) - zFun β ρ x₀ s =
      freeAt s v / survProd X₀ 1 (fires s) := by
    rw [zFun, zFun, rnewCount_recover hs hv]
    change ((rnewCount x₀ s + freeAt s v : ℕ) : ℝ) / survProd X₀ 1 (fires s) -
      ρ / β * sumInv X₀ (fires s) - _ = _
    push_cast
    ring
  rw [hΔ, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hπ0.le)]
  calc (freeAt s v : ℝ) / survProd X₀ 1 (fires s) ≤ d v / survProd X₀ 1 (fires s) :=
        div_le_div_of_nonneg_right (by exact_mod_cast freeAt_le s v) hπ0.le
    _ ≤ d v / survProd X₀ 1 J := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hπJ hπ0le

-- **The recovery martingale concentrates.**
theorem expect_stopFinal_zFun_sq_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (x₀ : Fin n → Fin 3) (J : ℕ)
    (hJ : 4 + 2 * J ≤ Fintype.card (HalfEdge d)) (s₀ : AnnState d) (hs₀ : AnnInvR x₀ s₀) :
    PMF.expect (stopFinal hβ.le hρ (Fintype.card (HalfEdge d) - 2 * J) s₀)
        (fun s => (zFun β ρ x₀ s - zFun β ρ x₀ s₀) ^ 2) ≤
      ((2 + ρ / β) / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2 * s₀.2.card / 2 +
        ∑ v ∈ univ.filter (fun v => s₀.1 v ≠ 2),
          (d v / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2 := by
  have hJr : (1 : ℝ) + 1 < (Fintype.card (HalfEdge d) : ℝ) - 2 * J := by
    have : ((4 + 2 * J : ℕ) : ℝ) ≤ Fintype.card (HalfEdge d) := by exact_mod_cast hJ
    push_cast at this; linarith
  refine expect_stopFinal_sq_le' hβ hρ (by omega) (AnnInvR x₀)
    (fun s hs s' hs' => annInvR_stopKernel hs hs') (zFun β ρ x₀) _
    (fun v => d v / survProd (Fintype.card (HalfEdge d)) 1 J)
    (fun s hs hst => ?_) (fun s hs hst v hv => ?_)
    (fun s hs hst h hhF hh1 h' hh' => ?_) s₀ hs₀
  · obtain ⟨-, hX⟩ := unstopped_facts hJ hs hst
    exact expect_annKernel_zFun hβ hs (by omega)
      (totalRate_ne_zero_of_not_stopped hβ hρ (by omega) hst)
  · obtain ⟨hj, -⟩ := unstopped_facts hJ hs hst
    exact abs_zFun_recover_le hs J hJr (by omega) hv
  · obtain ⟨hj, hX⟩ := unstopped_facts hJ hs hst
    exact abs_zFun_fire_le hβ hρ hs J hJr hj hX hhF hh1 hh'

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
