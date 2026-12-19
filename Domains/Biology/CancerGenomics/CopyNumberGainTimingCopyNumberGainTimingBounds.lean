/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.CopyNumberGainTiming

import Mathlib.Tactic.Linarith

/-!
# Copy-number gain timing for singular and mixed-length histories

`copyNumberGainTiming_bounds` proves
non-injectivity on the time simplex for singular square history matrices and, for finite
families with history-dependent gain counts and endpoints, attainment of stage maxima
whenever some history has a nonempty feasible set for `q`.

## Main results

* `copyNumberGainTiming_bounds` combines
  singular-history non-identifiability with mixed-length family attainment whenever some
  history has a nonempty feasible set for `q`.

Source: Z. Wang et al., "Evolving copy number gains promote tumor expansion and bolster
mutational diversification", Nature Communications 15 (2024) 2025, Methods, "Estimating the
upper bounds of SCNA timing", Eqs. (8)–(9) and the linear program after them,
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds

open Domains.Biology.CancerGenomics.CopyNumberGainTiming Finset Matrix

private theorem normalize_history {ι : Type*} [Fintype ι] {K : ℕ}
    (G : HistoryMatrix ι K) (t : Fin (K + 1) → ℝ) (ht : ∀ k, 0 ≤ t k)
    (hs : 0 < ∑ k, t k) :
    (fun k => t k / ∑ l, t l) ∈ timeSimplex K ∧
      G.weightedTime (fun k => t k / ∑ l, t l) = G.weightedTime t / ∑ l, t l ∧
      G.stateFreq (fun k => t k / ∑ l, t l) = G.stateFreq t := by
  refine ⟨⟨fun k => div_nonneg (ht k) hs.le, ?_⟩, ?_, ?_⟩
  · rw [← sum_div, div_self hs.ne']
  · simp only [HistoryMatrix.weightedTime, dotProduct, ← mul_div_assoc, ← sum_div]
  · funext j
    simp only [HistoryMatrix.stateFreq, mulVec, dotProduct, HistoryMatrix.weightedTime,
      ← mul_div_assoc, ← sum_div]
    exact div_div_div_cancel_right₀ hs.ne' _ _

private theorem singular_not_injOn (K : ℕ) (G : HistoryMatrix (Fin (K + 1)) K)
    (hdet : G.toMatrix.det = 0) : ¬Set.InjOn G.stateFreq (timeSimplex K) := by
  classical
  have hni : ¬Function.Injective G.toMatrix.mulVec := by
    intro hi
    have hu := (isUnit_iff_isUnit_det G.toMatrix).mp
      (mulVec_injective_iff_isUnit.mp hi)
    exact hu.ne_zero hdet
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hni
  let v := a - b
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hAv : G.toMatrix *ᵥ v = 0 := by
    simp only [v, mulVec_sub, hab, sub_self]
  let y : Fin (K + 1) → ℝ := fun k => |v k| + 1
  let x := y + v
  have hy : ∀ k, 0 < y k := fun k =>
    add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hx : ∀ k, 0 < x k := fun k => by
    dsimp [x, y]
    linarith [neg_abs_le (v k)]
  have hsy : 0 < ∑ k, y k := sum_pos (fun k _ => hy k) univ_nonempty
  have hsx : 0 < ∑ k, x k := sum_pos (fun k _ => hx k) univ_nonempty
  have hAxy : G.toMatrix *ᵥ x = G.toMatrix *ᵥ y := by
    change G.toMatrix *ᵥ (y + v) = G.toMatrix *ᵥ y
    rw [mulVec_add, hAv, add_zero]
  have hWxy : G.weightedTime x = G.weightedTime y := by
    rw [← G.sum_mulVec x, ← G.sum_mulVec y, hAxy]
  have hWy : 0 < G.weightedTime y := lt_of_lt_of_le hsy
    (sum_le_sum fun k _ => le_mul_of_one_le_left (hy k).le (G.one_le_stageCopies k))
  have hfreq : G.stateFreq x = G.stateFreq y := by
    funext j
    rw [HistoryMatrix.stateFreq, HistoryMatrix.stateFreq, hAxy, hWxy]
  have hnx := normalize_history G x (fun k => (hx k).le) hsx
  have hny := normalize_history G y (fun k => (hy k).le) hsy
  intro hinj
  have heq := hinj hnx.1 hny.1 (hnx.2.2.trans (hfreq.trans hny.2.2.symm))
  have hscale := congrArg G.weightedTime heq
  rw [hnx.2.1, hny.2.1, hWxy] at hscale
  have hsum : ∑ k, x k = ∑ k, y k := by
    have hc := (div_eq_div_iff hsx.ne' hsy.ne').mp hscale
    nlinarith
  have hxy : x = y := by
    funext k
    have hc := congrFun heq k
    rw [hsum] at hc
    exact (div_left_inj₀ hsy.ne').mp hc
  apply hv
  funext k
  have hc := congrFun hxy k
  change y k + v k = y k at hc
  exact (add_eq_left.mp hc)

/-- **Copy-number gain timing for singular and mixed-length histories.** For a square history
matrix `G : HistoryMatrix (Fin (K + 1)) K` with `G.toMatrix.det = 0`, the allele-state
distribution `G.stateFreq` is not injective on the time simplex `timeSimplex K`. For a finite
family of history matrices `H h : HistoryMatrix ι (K h)`, where history `h` has `K h` gains,
and an allele-state distribution `q` with some nonempty feasible set `(H h).feasible q`, every
choice of a stage `endpoint h` for each history has an attained maximum over the family: some
history `h` and timing `t` feasible for it give the greatest value of `u (endpoint h')` over all
histories `h'` and timings `u` feasible for `H h'`.

Compare, in `Domains.Biology.CancerGenomics.CopyNumberGainTiming`, `timing_unique` (an invertible
square history matrix identifies the timing), `isGreatest_stageBound` (one history) and
`exists_eq_familyStageBound` with `le_familyStageBound` (histories with the same number of gains, at
one common stage).

Source: Z. Wang et al., "Evolving copy number gains promote tumor expansion and bolster
mutational diversification", Nature Communications 15 (2024) 2025, Methods, "Estimating the
upper bounds of SCNA timing", Eqs. (8)–(9) and the linear program after them,
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). The source does not prove the
attainment of the maxima or the non-injectivity for a general singular square history matrix. -/
public theorem copyNumberGainTiming_bounds {α ι : Type*} [Fintype α] [Fintype ι] :
    (∀ (K : ℕ) (G : HistoryMatrix (Fin (K + 1)) K),
      G.toMatrix.det = 0 → ¬Set.InjOn G.stateFreq (timeSimplex K)) ∧
    (∀ (K : α → ℕ) (H : (h : α) → HistoryMatrix ι (K h)) (q : ι → ℝ),
      (∃ h, ((H h).feasible q).Nonempty) → ∀ endpoint : (h : α) → Fin (K h + 1),
        ∃ (h : α) (t : Fin (K h + 1) → ℝ), t ∈ (H h).feasible q ∧
          IsGreatest {x : ℝ | ∃ (h' : α) (u : Fin (K h' + 1) → ℝ),
            u ∈ (H h').feasible q ∧ x = u (endpoint h')} (t (endpoint h)))
    := by
  classical
  refine ⟨singular_not_injOn, ?_⟩
  intro K H q hfeas endpoint
  obtain ⟨h₁, hne₁⟩ := hfeas
  let bound := fun h => (H h).stageBound q (endpoint h)
  have hU : (univ : Finset α).Nonempty := ⟨h₁, mem_univ h₁⟩
  obtain ⟨h₀, _, he⟩ := exists_mem_eq_sup' hU bound
  have hle : ∀ h, bound h ≤ bound h₀ := fun h =>
    he ▸ le_sup' bound (mem_univ h)
  have hatt : ∃ h, ∃ t ∈ (H h).feasible q, t (endpoint h) = bound h₀ := by
    by_cases hne₀ : ((H h₀).feasible q).Nonempty
    · obtain ⟨t, ht, heq⟩ := (H h₀).exists_eq_stageBound hne₀ (endpoint h₀)
      exact ⟨h₀, t, ht, heq⟩
    · obtain ⟨t, ht, heq⟩ := (H h₁).exists_eq_stageBound hne₁ (endpoint h₁)
      have hzero : bound h₀ = 0 := (H h₀).stageBound_of_feasible_eq_empty
        (Set.not_nonempty_iff_eq_empty.mp hne₀) (endpoint h₀)
      have heqbound : bound h₁ = bound h₀ := le_antisymm (hle h₁)
        (hzero ▸ (H h₁).stageBound_nonneg q (endpoint h₁))
      exact ⟨h₁, t, ht, heq.trans heqbound⟩
  obtain ⟨h, t, ht, heq⟩ := hatt
  refine ⟨h, t, ht, ⟨⟨h, t, ht, rfl⟩, ?_⟩⟩
  rintro z ⟨h', u, hu, rfl⟩
  rw [heq]
  exact ((H h').le_stageBound hu (endpoint h')).trans (hle h')

end Domains.Biology.CancerGenomics.CopyNumberGainTimingCopyNumberGainTimingBounds
