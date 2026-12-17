/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRProducts

/-!
# The final state of the stopped annealed chain

Facts about the states charged by the final law of the stopped annealed chain: they satisfy the
invariants, are stopped, and keep at least `X₀ - 2 J` free half-edges (`mem_support_stopFinal`);
their free half-edges split into those of susceptible, infective, initially recovered and newly
recovered vertices (`card_eq_split`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MathlibExt.Combinatorics.PerfectMatching MathlibExt.Probability.AbsorptionLaw
open MathlibExt.Probability.Process.EventJumpHold MathlibExt.Probability.KernelMartingale
open ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ}

/-! ### Absorbing states -/

/-- Every state charged by the absorption law of a graded kernel is absorbing. -/
private theorem absorbing_of_mem_support_absorbLaw {S : Type*} {K : S → PMF S} {m : S → ℕ}
    (hK : IsGraded K m) (s : S) :
    ∀ s' ∈ (absorbLaw K m s).support, K s' = PMF.pure s' := by
  induction hN : m s using Nat.strong_induction_on generalizing s with
  | _ N ih =>
  rcases hK s with h | h
  · intro s' hs'
    rw [absorbLaw_of_pure h, PMF.mem_support_pure_iff] at hs'
    rw [hs']; exact h
  · intro s' hs'
    rw [absorbLaw_of_lt hK h, PMF.mem_support_bind_iff] at hs'
    obtain ⟨s₁, h₁, h₂⟩ := hs'
    exact ih _ (hN ▸ h s₁ h₁) s₁ rfl s' h₂

/-- A state charged by the final law of the stopped chain is stopped. -/
private theorem isStopped_of_mem_support_stopFinal (hβ : 0 < β) (hρ : 0 ≤ ρ) {Fmin : ℕ}
    (hFmin : 1 ≤ Fmin) (s₀ : AnnState d) {s : AnnState d}
    (hs : s ∈ (stopFinal hβ.le hρ Fmin s₀).support) : IsStopped Fmin s := by
  have habs := absorbing_of_mem_support_absorbLaw (stopKernel_isGraded hβ.le hρ Fmin) s₀ s hs
  by_contra hst
  have hW := totalRate_ne_zero_of_not_stopped hβ hρ hFmin hst
  simp only [stopKernel, hst, ite_false] at habs
  rcases annKernel_isGraded hβ.le hρ s with h | h
  · rw [annKernel, jumpPMF, dite_eq_right hW] at h
    obtain ⟨e, he⟩ := (eventPMF (annRate β ρ) (annRate_nonneg hβ.le hρ) s hW).support_nonempty
    have hmem : annSucc e s ∈ (annKernel hβ.le hρ s).support := by
      rw [annKernel, jumpPMF, dite_eq_right hW, PMF.mem_support_map_iff]; exact ⟨e, he, rfl⟩
    rw [habs, PMF.mem_support_pure_iff] at hmem
    have := annGrade_annSucc_lt (rate_ne_zero_of_mem_support_eventPMF he)
    rw [hmem] at this; exact lt_irrefl _ this
  · obtain ⟨s', hs'⟩ := (annKernel hβ.le hρ s).support_nonempty
    have hlt := h s' hs'
    rw [habs, PMF.mem_support_pure_iff] at hs'
    rw [hs'] at hlt; exact lt_irrefl _ hlt

/-! ### The invariants along the stopped chain -/

-- The invariants of the stopped chain: `AnnInvR`, and at least `X₀ - 2 J` free half-edges.
private def StopInv (x₀ : Fin n → Fin 3) (J : ℕ) (s : AnnState d) : Prop :=
  AnnInvR x₀ s ∧ Fintype.card (HalfEdge d) - 2 * J ≤ s.2.card

private theorem stopInv_stopKernel {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {x₀ : Fin n → Fin 3} {J : ℕ}
    {s : AnnState d} (hs : StopInv x₀ J s) {s' : AnnState d}
    (hs' : s' ∈ (stopKernel hβ hρ (Fintype.card (HalfEdge d) - 2 * J) s).support) :
    StopInv x₀ J s' := by
  refine ⟨annInvR_stopKernel hs.1 hs', ?_⟩
  by_cases hst : IsStopped (Fintype.card (HalfEdge d) - 2 * J) s
  · simp only [stopKernel, hst, ite_true, PMF.mem_support_pure_iff] at hs'
    rw [hs']; exact hs.2
  · simp only [stopKernel, hst, ite_false] at hs'
    by_cases hW : totalRate (annRate β ρ) s = 0
    · rw [annKernel, jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW,
        PMF.mem_support_pure_iff] at hs'
      rw [hs']; exact hs.2
    · obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
      unfold IsStopped at hst
      push Not at hst
      have hlt := hst.1
      obtain ⟨m, hm⟩ := hs.1.1.2
      have hle : s.2.card ≤ Fintype.card (HalfEdge d) := card_le_univ _
      rcases e with ⟨h, h'⟩ | j
      · have hp : h ∈ s.2 ∧ s.1 h.1 = 1 ∧ h' ∈ s.2.erase h := by
          simp only [annRate] at he
          split_ifs at he with hc
          · exact hc
          · exact absurd rfl he
        simp only [annSucc, erase₂]
        rw [card_erase_of_mem hp.2.2, card_erase_of_mem hp.1]
        omega
      · exact hs.2

private theorem stopInv_start (x₀ : Fin n → Fin 3) (J : ℕ) : StopInv (d := d) x₀ J (x₀, univ) :=
  ⟨annInvR_start x₀, by simp⟩

/-- **The states charged by the final law of the stopped chain** satisfy the invariants and
are stopped. -/
private theorem mem_support_stopFinal (hβ : 0 < β) (hρ : 0 ≤ ρ) (x₀ : Fin n → Fin 3) (J : ℕ)
    (hJ : 1 + 2 * J ≤ Fintype.card (HalfEdge d)) {s : AnnState d}
    (hs : s ∈ (stopFinal hβ.le hρ (Fintype.card (HalfEdge d) - 2 * J) (x₀, univ)).support) :
    StopInv x₀ J s ∧ IsStopped (Fintype.card (HalfEdge d) - 2 * J) s := by
  refine ⟨mem_support_iterLaw
    (K := stopKernel hβ.le hρ (Fintype.card (HalfEdge d) - 2 * J)) (P := StopInv x₀ J)
    (fun s hs s' hs' => stopInv_stopKernel hs hs') (annGrade (x₀, (univ : Finset (HalfEdge d))))
    (x₀, univ) (stopInv_start x₀ J) s hs,
    isStopped_of_mem_support_stopFinal hβ hρ (by omega) _ hs⟩

/-! ### Splitting the free half-edges -/

private theorem card_eq_split {x₀ : Fin n → Fin 3} {s : AnnState d} (hs : AnnInvR x₀ s) :
    (s.2.card : ℝ) = (∑ i ∈ univ.filter (fun i => s.1 i = 0), d i : ℕ) + freeInf s +
      r0Count x₀ s + rnewCount x₀ s := by
  have hS : (s.2.filter fun h => s.1 h.1 = 0).card =
      ∑ i ∈ univ.filter (fun i => s.1 i = 0), d i := by
    rw [← card_filter_halfEdge (fun i => s.1 i = 0)]
    congr 1
    ext h
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hh => hh.2, fun hh => ⟨hs.1.1 h hh, hh⟩⟩
  have hR0 : r0Count x₀ s = (s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 = 2).card := by
    unfold r0Count
    congr 1
    exact filter_congr fun h _ => ⟨fun hh => ⟨hs.2 h.1 hh, hh⟩, fun hh => hh.2⟩
  rw [← hS, hR0, freeInf, rnewCount]
  have h1 := card_filter_add_card_filter_not (s := s.2) (fun h => s.1 h.1 = 0)
  have h2 := card_filter_add_card_filter_not
    (s := s.2.filter fun h => ¬ s.1 h.1 = 0) (fun h => s.1 h.1 = 1)
  have h3 := card_filter_add_card_filter_not
    (s := (s.2.filter fun h => ¬ s.1 h.1 = 0).filter fun h => ¬ s.1 h.1 = 1)
    (fun h => x₀ h.1 = 2)
  simp only [filter_filter] at h2 h3
  have e1 : (s.2.filter fun h => ¬ s.1 h.1 = 0 ∧ s.1 h.1 = 1) = s.2.filter fun h => s.1 h.1 = 1 :=
    filter_congr fun h _ => ⟨fun hh => hh.2, fun hh => ⟨by rw [hh]; decide, hh⟩⟩
  have e2 : (s.2.filter fun h => (¬ s.1 h.1 = 0 ∧ ¬ s.1 h.1 = 1) ∧ x₀ h.1 = 2) =
      s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 = 2 := by
    refine filter_congr fun h _ => ⟨fun hh => ⟨?_, hh.2⟩, fun hh => ⟨⟨?_, ?_⟩, hh.2⟩⟩
    · have := hh.1; revert this; generalize s.1 h.1 = c; fin_cases c <;> simp
    · rw [hh.1]; decide
    · rw [hh.1]; decide
  have e3 : (s.2.filter fun h => (¬ s.1 h.1 = 0 ∧ ¬ s.1 h.1 = 1) ∧ ¬ x₀ h.1 = 2) =
      s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2 := by
    refine filter_congr fun h _ => ⟨fun hh => ⟨?_, hh.2⟩, fun hh => ⟨⟨?_, ?_⟩, hh.2⟩⟩
    · have := hh.1; revert this; generalize s.1 h.1 = c; fin_cases c <;> simp
    · rw [hh.1]; decide
    · rw [hh.1]; decide
  rw [e1] at h2
  rw [e2, e3] at h3
  have : s.2.card = (s.2.filter fun h => s.1 h.1 = 0).card +
      (s.2.filter fun h => s.1 h.1 = 1).card +
      (s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 = 2).card +
      (s.2.filter fun h => s.1 h.1 = 2 ∧ x₀ h.1 ≠ 2).card := by omega
  exact_mod_cast this

private theorem susc_eq_sum (k : ℕ) (s : AnnState d) :
    (susc k s : ℝ) = ∑ i, (if s.1 i = 0 ∧ d i = k then (1 : ℝ) else 0) := by
  rw [susc, card_filter]; push_cast; rfl

/-- `∑_{k ≤ K} k S_k` is at most the total degree of the susceptible vertices. -/
private theorem sum_mul_susc_le (s : AnnState d) (K : ℕ) :
    ∑ k ∈ range (K + 1), (k : ℝ) * susc k s ≤
      ((∑ i ∈ univ.filter (fun i => s.1 i = 0), d i : ℕ) : ℝ) := by
  simp_rw [susc_eq_sum, mul_sum]
  rw [sum_comm, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases h0 : s.1 i = 0
  · rw [ite_eq_left h0]
    simp only [h0, true_and, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range (K + 1)) (d i) (fun k => (k : ℝ))]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _
  · rw [ite_eq_right h0]
    exact le_of_eq (sum_eq_zero fun k _ => by simp [h0])

/-- `∑_{k ≤ K} S_k` is at most the number of susceptible vertices. -/
private theorem sum_susc_le (s : AnnState d) (K : ℕ) :
    ∑ k ∈ range (K + 1), (susc k s : ℝ) ≤ count 0 s.1 := by
  simp_rw [susc_eq_sum]
  rw [sum_comm, count, card_filter, Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h0 : s.1 i = 0
  · simp only [h0, true_and]
    rw [sum_ite_eq (range (K + 1)) (d i) (fun _ => (1 : ℝ))]
    split_ifs <;> norm_num
  · simp [h0]

/-! ### The master inequality at a fixed size -/

private theorem fires_le_of_stopInv {x₀ : Fin n → Fin 3} {J : ℕ} {s : AnnState d}
    (hs : StopInv x₀ J s) : fires s ≤ J := by
  have hc := fires_cast hs.1.1
  have h2 := hs.2
  have hle : s.2.card ≤ Fintype.card (HalfEdge d) := card_le_univ _
  have : (fires s : ℝ) ≤ J := by
    have : ((Fintype.card (HalfEdge d) - 2 * J : ℕ) : ℝ) ≤ s.2.card := by exact_mod_cast h2
    by_cases hJ : 2 * J ≤ Fintype.card (HalfEdge d)
    · rw [Nat.cast_sub hJ, Nat.cast_mul] at this; push_cast at this; linarith
    · have : (Fintype.card (HalfEdge d) : ℝ) < 2 * J := by exact_mod_cast (by omega : _ < 2 * J)
      have : (s.2.card : ℝ) ≥ 0 := Nat.cast_nonneg _
      linarith
  exact_mod_cast this

/-- From the ratio bound at the end, a lower bound on the count. -/
private theorem ratio_lower {X₀ k J j : ℕ} (hJ : (k : ℝ) + 1 < (X₀ : ℝ) - 2 * J) (hj : j ≤ J)
    {cnt r₀ a : ℝ} (hcnt : 0 ≤ cnt) (hdev : r₀ - a < cnt / survProd X₀ k j) :
    survProd X₀ k J * (r₀ - a) ≤ cnt := by
  have hπJ : 0 < survProd X₀ k J := survProd_pos hJ
  have hπj : survProd X₀ k J ≤ survProd X₀ k j := survProd_antitone hJ hj
  have hπj0 : 0 < survProd X₀ k j := lt_of_lt_of_le hπJ hπj
  by_cases h : 0 ≤ r₀ - a
  · have h1 : (r₀ - a) * survProd X₀ k j ≤ cnt := by
      rw [lt_div_iff₀ hπj0] at hdev; exact hdev.le
    calc survProd X₀ k J * (r₀ - a) ≤ survProd X₀ k j * (r₀ - a) :=
          mul_le_mul_of_nonneg_right hπj h
      _ = (r₀ - a) * survProd X₀ k j := mul_comm _ _
      _ ≤ cnt := h1
  · push Not at h
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hπJ.le h.le) hcnt

private theorem fires_start (x₀ : Fin n → Fin 3) : fires (d := d) (x₀, univ) = 0 := by simp [fires]

private theorem suscRatio_start (k : ℕ) (x₀ : Fin n → Fin 3) :
    suscRatio k (d := d) (x₀, univ) = susc k (d := d) (x₀, univ) := by
  simp [suscRatio, fires_start, survProd_zero]

private theorem r0Ratio_start (x₀ : Fin n → Fin 3) :
    r0Ratio (d := d) x₀ (x₀, univ) = r0Count (d := d) x₀ (x₀, univ) := by
  simp [r0Ratio, fires_start, survProd_zero]

private theorem zFun_start (x₀ : Fin n → Fin 3) : zFun (d := d) β ρ x₀ (x₀, univ) = 0 := by
  have : rnewCount (d := d) x₀ (x₀, univ) = 0 := by
    simp only [rnewCount, card_eq_zero, filter_eq_empty_iff]
    intro h _ hh; exact hh.2 hh.1
  simp [zFun, fires_start, survProd_zero, sumInv, this]

/-- **No bad end on the good event.** At a stopped final state where every martingale function
is within `a` of its start, the chain has no free infective half-edge left and at least
`count 0 x₀ - c` susceptibles, provided the deterministic inequalities `hD1` and `hD2` hold. -/
private theorem not_bad_of_good (x₀ : Fin n → Fin 3) (J K : ℕ) (a c : ℝ)
    (hJ : 2 * K + 4 + 2 * J ≤ Fintype.card (HalfEdge d))
    (hD1 : (Fintype.card (HalfEdge d) : ℝ) - 2 * J -
        ∑ k ∈ range (K + 1), (k : ℝ) * (survProd (Fintype.card (HalfEdge d)) k J *
          (susc k (d := d) (x₀, univ) - a)) -
        survProd (Fintype.card (HalfEdge d)) 1 J * (r0Count (d := d) x₀ (x₀, univ) - a) -
        survProd (Fintype.card (HalfEdge d)) 1 J *
          (ρ / β * sumInv (Fintype.card (HalfEdge d)) J - a) < 1)
    (hD2 : (count 0 x₀ : ℝ) - c ≤ ∑ k ∈ range (K + 1),
        survProd (Fintype.card (HalfEdge d)) k J * (susc k (d := d) (x₀, univ) - a))
    {s : AnnState d} (hsupp : StopInv x₀ J s ∧ IsStopped (Fintype.card (HalfEdge d) - 2 * J) s)
    (hk : ∀ k ∈ range (K + 1), |suscRatio k s - suscRatio k (d := d) (x₀, univ)| < a)
    (hr : |r0Ratio x₀ s - r0Ratio (d := d) x₀ (x₀, univ)| < a)
    (hz : |zFun β ρ x₀ s - zFun (d := d) β ρ x₀ (x₀, univ)| < a) :
    ¬ ((count 0 s.1 : ℝ) < count 0 x₀ - c ∨ freeInf s ≠ 0) := by
  set X₀ := Fintype.card (HalfEdge d)
  obtain ⟨hinv, hst⟩ := hsupp
  have hj : fires s ≤ J := fires_le_of_stopInv hinv
  have hJr : ∀ k ∈ range (K + 1), (k : ℝ) + 1 < (X₀ : ℝ) - 2 * J := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : ((2 * K + 4 + 2 * J : ℕ) : ℝ) ≤ X₀ := by exact_mod_cast hJ
    have : (k : ℝ) ≤ K := by exact_mod_cast hkK
    push_cast at *; linarith
  have hJ1 : ((1 : ℕ) : ℝ) + 1 < (X₀ : ℝ) - 2 * J := by
    have : ((2 * K + 4 + 2 * J : ℕ) : ℝ) ≤ X₀ := by exact_mod_cast hJ
    push_cast at this ⊢; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  -- lower bounds on the susceptible counts
  have hsusc : ∀ k ∈ range (K + 1), survProd X₀ k J * (susc k (d := d) (x₀, univ) - a) ≤
      susc k s := by
    intro k hkr
    refine ratio_lower (hJr k hkr) hj (Nat.cast_nonneg _) ?_
    have h := hk k hkr
    rw [suscRatio_start] at h
    rw [abs_lt] at h
    have : suscRatio k s = susc k s / survProd X₀ k (fires s) := rfl
    linarith
  have hr0 : survProd X₀ 1 J * (r0Count (d := d) x₀ (x₀, univ) - a) ≤ r0Count x₀ s := by
    refine ratio_lower hJ1 hj (Nat.cast_nonneg _) ?_
    rw [r0Ratio_start, abs_lt] at hr
    have : r0Ratio x₀ s = r0Count x₀ s / survProd X₀ 1 (fires s) := rfl
    linarith
  -- no free infective half-edge is left
  have hfree : freeInf s = 0 := by
    by_contra hne
    have hcardF : s.2.card ≤ X₀ - 2 * J := by
      rcases hst with h | h
      · exact h
      · exact absurd h hne
    have hcardeq : s.2.card = X₀ - 2 * J := le_antisymm hcardF hinv.2
    have hjJ : fires s = J := by
      have hc := fires_cast hinv.1.1
      rw [hcardeq, Nat.cast_sub (by omega), Nat.cast_mul] at hc
      have : (fires s : ℝ) = J := by push_cast at hc; linarith
      exact_mod_cast this
    have hπ1 : 0 < survProd X₀ 1 J := survProd_pos hJ1
    have hrnew : survProd X₀ 1 J * (ρ / β * sumInv X₀ J - a) < rnewCount x₀ s := by
      rw [zFun_start, sub_zero, abs_lt] at hz
      have hzdef : zFun β ρ x₀ s = rnewCount x₀ s / survProd X₀ 1 J - ρ / β * sumInv X₀ J := by
        rw [zFun, hjJ]
      rw [hzdef] at hz
      have : ρ / β * sumInv X₀ J - a < rnewCount x₀ s / survProd X₀ 1 J := by linarith
      rw [lt_div_iff₀ hπ1] at this
      linarith
    have hsplit := card_eq_split hinv.1
    have hXS := sum_mul_susc_le s K
    have hsum : ∑ k ∈ range (K + 1), (k : ℝ) * (survProd X₀ k J *
        (susc k (d := d) (x₀, univ) - a)) ≤ ∑ k ∈ range (K + 1), (k : ℝ) * susc k s :=
      sum_le_sum fun k hkr => mul_le_mul_of_nonneg_left (hsusc k hkr) (Nat.cast_nonneg _)
    have hcard_r : (s.2.card : ℝ) = (X₀ : ℝ) - 2 * J := by
      rw [hcardeq, Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
    have hlt : (freeInf s : ℝ) < 1 := by linarith
    have : freeInf s < 1 := by exact_mod_cast hlt
    omega
  -- enough susceptibles are left
  rintro (hbad | hbad)
  · have h1 := sum_susc_le s K
    have h2 : ∑ k ∈ range (K + 1), survProd X₀ k J * (susc k (d := d) (x₀, univ) - a) ≤
        ∑ k ∈ range (K + 1), (susc k s : ℝ) := sum_le_sum hsusc
    linarith
  · exact hbad hfree

private theorem toReal_toOuterMeasure_dev_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : PMF α) (g : α → ℝ) (g₀ : ℝ)
    {a B : ℝ} (ha : 0 < a) (hB : PMF.expect q (fun s => (g s - g₀) ^ 2) ≤ B) :
    (q.toOuterMeasure {s | a ≤ |g s - g₀|}).toReal ≤ B / a ^ 2 :=
  (toOuterMeasure_le_expect_sq q (fun s => g s - g₀) ha).trans
    (div_le_div_of_nonneg_right hB (by positivity))

/-- **Bad final states of the stopped chain, at a fixed size.** Let `d` be a degree sequence,
`β > 0` and `ρ ≥ 0`, let `x₀` be initial vertex states, let `J, K ∈ ℕ`, `a > 0` and `c ∈ ℝ`. Write
`X₀` for the number of half-edges of `d`, `π_k = survProd X₀ k J`, `n_S` for the number of
susceptible vertices of `x₀`, `S_k` for the number of them of degree `k`, `R` for the number of
half-edges at vertices `i` with `x₀ i = 2`, and `Σ = ∑_{i < J} 1 / survProd X₀ 1 i` (`sumInv`).
Assume `2 K + 4 + 2 J ≤ X₀`,
`X₀ - 2 J - ∑_{k ≤ K} k π_k (S_k - a) - π_1 (R - a) - π_1 ((ρ / β) Σ - a) < 1` and
`n_S - c ≤ ∑_{k ≤ K} π_k (S_k - a)`. Then the probability that the stopped chain with
`Fmin = X₀ - 2 J` (`stopFinal`), started from `(x₀, all half-edges)`, ends with fewer than
`n_S - c` susceptible vertices or with a free half-edge at an infective vertex is at most
`∑_{k ≤ K} (2 / π_k)² X₀ / (2 a²) + (2 / π_1)² X₀ / (2 a²) +
(((2 + ρ / β) / π_1)² X₀ / 2 + ∑_v (d_v / π_1)²) / a²`, where the last sum runs over the vertices
`v` with `x₀ v ≠ 2`.

Source: derived here, from Chebyshev's inequality (`toOuterMeasure_le_expect_sq`) for the
functions `suscRatio k`, `r0Ratio` and `zFun` at the end of the stopped chain. -/
theorem stopFinal_bad_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (x₀ : Fin n → Fin 3) (J K : ℕ) (a c : ℝ)
    (ha : 0 < a) (hJ : 2 * K + 4 + 2 * J ≤ Fintype.card (HalfEdge d))
    (hD1 : (Fintype.card (HalfEdge d) : ℝ) - 2 * J -
        ∑ k ∈ range (K + 1), (k : ℝ) * (survProd (Fintype.card (HalfEdge d)) k J *
          (susc k (d := d) (x₀, univ) - a)) -
        survProd (Fintype.card (HalfEdge d)) 1 J * (r0Count (d := d) x₀ (x₀, univ) - a) -
        survProd (Fintype.card (HalfEdge d)) 1 J *
          (ρ / β * sumInv (Fintype.card (HalfEdge d)) J - a) < 1)
    (hD2 : (count 0 x₀ : ℝ) - c ≤ ∑ k ∈ range (K + 1),
        survProd (Fintype.card (HalfEdge d)) k J * (susc k (d := d) (x₀, univ) - a)) :
    ((stopFinal (d := d) hβ.le hρ (Fintype.card (HalfEdge d) - 2 * J) (x₀, univ)).toOuterMeasure
        {s | (count 0 s.1 : ℝ) < count 0 x₀ - c ∨ freeInf s ≠ 0}).toReal ≤
      ∑ k ∈ range (K + 1), (2 / survProd (Fintype.card (HalfEdge d)) k J) ^ 2 *
          Fintype.card (HalfEdge d) / 2 / a ^ 2 +
        (2 / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2 * Fintype.card (HalfEdge d) / 2 /
          a ^ 2 +
        (((2 + ρ / β) / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2 *
            Fintype.card (HalfEdge d) / 2 +
          ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2),
            (d v / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2) / a ^ 2 := by
  classical
  set X₀ := Fintype.card (HalfEdge d)
  set q := stopFinal hβ.le hρ (X₀ - 2 * J) (x₀, (univ : Finset (HalfEdge d)))
  set s₀ : AnnState d := (x₀, univ)
  set Dk : ℕ → Set (AnnState d) := fun k => {s | a ≤ |suscRatio k s - suscRatio k s₀|}
  set Dr : Set (AnnState d) := {s | a ≤ |r0Ratio x₀ s - r0Ratio x₀ s₀|}
  set Dz : Set (AnnState d) := {s | a ≤ |zFun β ρ x₀ s - zFun β ρ x₀ s₀|}
  set Bad : Set (AnnState d) := {s | (count 0 s.1 : ℝ) < count 0 x₀ - c ∨ freeInf s ≠ 0}
  have hsub : Bad ∩ q.support ⊆ ((⋃ k ∈ range (K + 1), Dk k) ∪ Dr) ∪ Dz := by
    intro s ⟨hbad, hs⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨hk, hr⟩, hz⟩ := hnot
    refine not_bad_of_good x₀ J K a c hJ hD1 hD2
      (mem_support_stopFinal hβ hρ x₀ J (by omega) hs) (fun k hkr => ?_) ?_ ?_ hbad
    · have := hk k; simp only [Dk, Set.mem_ofPred_eq, not_le] at this; exact this hkr
    · simpa [Dr] using hr
    · simpa [Dz] using hz
  have hμ : q.toOuterMeasure Bad ≤
      ∑ k ∈ range (K + 1), q.toOuterMeasure (Dk k) + q.toOuterMeasure Dr +
        q.toOuterMeasure Dz := by
    rw [← PMF.toOuterMeasure_apply_inter_support]
    refine (MeasureTheory.measure_mono hsub).trans ?_
    refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact MeasureTheory.measure_biUnion_finset_le _ _
  have hfin : ∀ S : Set (AnnState d), q.toOuterMeasure S ≠ ∞ := fun S =>
    PMF.toOuterMeasure_ne_top q S
  have hreal : (q.toOuterMeasure Bad).toReal ≤
      ∑ k ∈ range (K + 1), (q.toOuterMeasure (Dk k)).toReal + (q.toOuterMeasure Dr).toReal +
        (q.toOuterMeasure Dz).toReal := by
    have := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr
        fun k _ => hfin _, hfin _⟩, hfin _⟩) hμ
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun k _ => hfin _,
      hfin _⟩) (hfin _), ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun k _ => hfin _) (hfin _),
      ENNReal.toReal_sum fun k _ => hfin _] at this
  have hJ' : 4 + 2 * J ≤ X₀ := by omega
  refine hreal.trans (add_le_add (add_le_add (sum_le_sum fun k hkr => ?_) ?_) ?_)
  · have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hkr)
    exact toReal_toOuterMeasure_dev_le q _ _ ha
      ((expect_stopFinal_suscRatio_sq_le hβ hρ k J (by omega) s₀ (annInv_start x₀)).trans
        (le_of_eq (by simp only [s₀, Finset.card_univ]; rfl)))
  · exact toReal_toOuterMeasure_dev_le q _ _ ha
      ((expect_stopFinal_r0Ratio_sq_le hβ hρ x₀ J hJ' s₀ (annInvR_start x₀)).trans
        (le_of_eq (by simp only [s₀, Finset.card_univ]; rfl)))
  · exact toReal_toOuterMeasure_dev_le q _ _ ha
      ((expect_stopFinal_zFun_sq_le hβ hρ x₀ J hJ' s₀ (annInvR_start x₀)).trans
        (le_of_eq (by simp only [s₀, Finset.card_univ]; rfl)))

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
