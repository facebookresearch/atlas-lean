/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Monotonicity
public import MathlibExt.GameTheory.MechanismDesign.SellQuantileLimit
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-! # Parameter-independent pieces of the Case I.1 one-step argument (JQ §4.3)

* `sellQuantile_eq_of_eqOn_tail` (locality): a larger curve that agrees with `r` on `[q₀, 1]`
  sells every price `p` with `sellQuantile r p ≥ q₀` with the same probability. A raise of a
  curve on quantiles below `q₀` changes anonymous pricing only above the price `r(q₀)/q₀`.
* `eventually_sellQuantile_lt` (upper semicontinuity under uniform convergence): if curves
  `rₙ → r` uniformly on `[0, 1]` and prices `pₙ → p`, then eventually
  `sellQuantile rₙ pₙ < sellQuantile r p + ε`. No density or atom assumption; buying at equality.
* `eventually_apRevenue_lt`: the anonymous revenue `p (1 - ∏ᵢ (1 - sellQuantile rᵢ p))` is jointly
  upper semicontinuous under uniform convergence of each buyer's curve.
* `hull` with `le_hull`, `hull_zero`, `hull_le_add`: the concave hull of `r` and `(0, c)` lies
  between `r` and `r + (c - r(0))`, so raises converge uniformly as `c ↓ r(0)`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {r s : ℝ → ℝ}

/-! ## Locality -/

/- If `s ≥ r` agrees with `r` on `[q₀, 1]`, prices with `sellQuantile r p ≥ q₀` sell equally. -/
theorem sellQuantile_eq_of_eqOn_tail (h0 : 0 ≤ r 0)
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) {q₀ : ℝ} (heq : ∀ q ∈ Icc q₀ 1, s q = r q) {p : ℝ}
    (hp : q₀ ≤ sellQuantile r p) : sellQuantile s p = sellQuantile r p :=
  sellQuantile_eq_of_eqOn_Icc h0 hle heq hp

/-! ## Upper semicontinuity -/

/- **Upper semicontinuity of the selling quantile.** -/
theorem eventually_sellQuantile_lt {ι : Type*} {l : Filter ι} {R : ι → ℝ → ℝ} {P : ι → ℝ}
    (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0)
    (hR : ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ Icc (0 : ℝ) 1, |R n q - r q| < ε) {p : ℝ}
    (hP : Tendsto P l (𝓝 p)) (hR0 : ∀ n, 0 ≤ R n 0) (hRc : ∀ n, ContinuousOn (R n) (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, sellQuantile (R n) (P n) < sellQuantile r p + ε :=
  eventually_sellQuantile_lt_add hc h0 hR hP hR0 hRc hε

/-! ## Anonymous revenue of an instance given by curves -/

/-- `apCurve rr p` is `p * (1 - ∏ i, (1 - sellQuantile (rr i) p))`, the curve-level anonymous
pricing revenue at price `p`. -/
noncomputable def apCurve {N : ℕ} (rr : Fin N → ℝ → ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ i, (1 - sellQuantile (rr i) p))

/-- For `x, y : Fin N → ℝ` with `x i, y i ∈ [0, 1]`, `1 - ∏ i, (1 - x i) ≤ 1 - ∏ i, (1 - y i) +
∑ i, (max (x i) (y i) - y i)`. -/
lemma one_sub_prod_le {N : ℕ} (x y : Fin N → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i, (1 - x i) ≤ 1 - ∏ i, (1 - y i) + ∑ i, (max (x i) (y i) - y i) := by
  have h1 := prod_sub_prod_le_sum (fun i => 1 - y i) (fun i => 1 - max (x i) (y i))
    (fun i => by linarith [max_le (hx i).2 (hy i).2])
    (fun i => by linarith [le_max_right (x i) (y i)])
    (fun i => by linarith [(hy i).1])
  have h2 : ∏ i, (1 - max (x i) (y i)) ≤ ∏ i, (1 - x i) :=
    Finset.prod_le_prod₀ (fun i _ => by linarith [max_le (hx i).2 (hy i).2])
      (fun i _ => by linarith [le_max_left (x i) (y i)])
  simp only [sub_sub_sub_cancel_left] at h1
  linarith

/-- For `x : Fin N → ℝ` with `x i ∈ [0, 1]`, `1 - ∏ i, (1 - x i) ≤ ∑ i, x i`. -/
lemma one_sub_prod_le_sum {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i, (1 - x i) ≤ ∑ i, x i := by
  have := prod_sub_prod_le_sum (fun _ => (1 : ℝ)) (fun i => 1 - x i)
    (fun i => by linarith [(hx i).2]) (fun i => by linarith [(hx i).1]) (fun _ => le_rfl)
  simpa using this

/-- **Joint upper semicontinuity of curve-level anonymous revenue.** For curves `rr i`
continuous on `[0, 1]` with `0 ≤ rr i 0`, families `R n i` continuous on `[0, 1]` with `0 ≤ R n
i 0` converging uniformly to `rr i` on `[0, 1]` along filter `l`, prices `P n → p > 0` along
`l`, and `ε > 0`, eventually `apCurve (R n) (P n) < apCurve rr p + ε`. -/
theorem eventually_apCurve_lt {N : ℕ} {ι : Type*} {l : Filter ι} {R : ι → Fin N → ℝ → ℝ}
    {P : ι → ℝ} {rr : Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ Icc (0 : ℝ) 1, |R n i q - rr i q| < ε)
    (hR0 : ∀ n i, 0 ≤ R n i 0) (hRc : ∀ n i, ContinuousOn (R n i) (Icc 0 1)) {p : ℝ}
    (hp : 0 < p) (hP : Tendsto P l (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, apCurve (R n) (P n) < apCurve rr p + ε := by
  set δ := ε / (4 * (p + ε) * (N + 1))
  have hδ : 0 < δ := by positivity
  have hs : ∀ i, ∀ᶠ n in l, sellQuantile (R n i) (P n) < sellQuantile (rr i) p + δ :=
    fun i => eventually_sellQuantile_lt (hc i) (h0 i) (hR i) hP (fun n => hR0 n i)
      (fun n => hRc n i) hδ
  have hall : ∀ᶠ n in l, ∀ i, sellQuantile (R n i) (P n) < sellQuantile (rr i) p + δ :=
    eventually_all.mpr hs
  have hPn : ∀ᶠ n in l, P n < p + ε / 2 ∧ 0 < P n := by
    have h1 := hP.eventually (gt_mem_nhds (show p < p + ε / 2 by linarith))
    have h2 := hP.eventually (lt_mem_nhds hp)
    exact h1.and h2
  filter_upwards [hall, hPn] with n hn hpn
  set x : Fin N → ℝ := fun i => sellQuantile (R n i) (P n)
  set y : Fin N → ℝ := fun i => sellQuantile (rr i) p
  have hx : ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun i => (sellQuantile_mem (hRc n i) (hR0 n i) _).1
  have hy : ∀ i, y i ∈ Icc (0 : ℝ) 1 := fun i => (sellQuantile_mem (hc i) (h0 i) _).1
  have hb := one_sub_prod_le x y hx hy
  have hsum : ∑ i, (max (x i) (y i) - y i) ≤ N * δ := by
    have : ∀ i, max (x i) (y i) - y i ≤ δ := fun i => by
      rcases le_total (x i) (y i) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith [hn i]
    calc ∑ i, (max (x i) (y i) - y i) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
      _ = N * δ := by simp
  have hf0 : 0 ≤ 1 - ∏ i, (1 - y i) := by
    have : ∏ i, (1 - y i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [(hy i).2])
      (fun i _ => by linarith [(hy i).1])
    linarith
  have hf1 : 1 - ∏ i, (1 - y i) ≤ 1 := by
    have : 0 ≤ ∏ i, (1 - y i) := Finset.prod_nonneg fun i _ => by linarith [(hy i).2]
    linarith
  have hfx0 : 0 ≤ 1 - ∏ i, (1 - x i) := by
    have : ∏ i, (1 - x i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [(hx i).2])
      (fun i _ => by linarith [(hx i).1])
    linarith
  unfold apCurve
  change P n * (1 - ∏ i, (1 - x i)) < p * (1 - ∏ i, (1 - y i)) + ε
  have hNδ : (p + ε / 2) * (N * δ) ≤ ε / 4 := by
    have hN : (N : ℝ) ≤ N + 1 := by linarith
    have hpe : p + ε / 2 ≤ p + ε := by linarith
    have hNn : (0 : ℝ) ≤ N := N.cast_nonneg
    calc (p + ε / 2) * (N * δ) ≤ (p + ε) * ((N + 1) * δ) := by
          apply mul_le_mul hpe (mul_le_mul_of_nonneg_right hN hδ.le) (by positivity) (by positivity)
      _ = ε / 4 := by simp only [δ]; field_simp
  have hPf : P n * (1 - ∏ i, (1 - x i)) ≤ P n * (1 - ∏ i, (1 - y i)) + P n * (N * δ) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hb.trans (by linarith)) hpn.2.le
  have h2 : P n * (1 - ∏ i, (1 - y i)) ≤ (p + ε / 2) * (1 - ∏ i, (1 - y i)) :=
    mul_le_mul_of_nonneg_right hpn.1.le hf0
  have h3 : P n * (N * δ) ≤ (p + ε / 2) * (N * δ) :=
    mul_le_mul_of_nonneg_right hpn.1.le (by positivity)
  have h4 : (p + ε / 2) * (1 - ∏ i, (1 - y i)) ≤ p * (1 - ∏ i, (1 - y i)) + ε / 2 := by
    nlinarith
  linarith

/-! ## Small raises stay feasible away from `β` -/

section Raise

variable {N : ℕ} {rr : Fin N → ℝ → ℝ} {R : ℝ → Fin N → ℝ → ℝ}

/-- For curves `rr' i` continuous on `[0, 1]` with `0 ≤ rr' i 0` and `0 ≤ p`, `apCurve rr' p ≤ ∑
i, p * sellQuantile (rr' i) p`. -/
lemma apCurve_le_sum (rr' : Fin N → ℝ → ℝ) (hc : ∀ i, ContinuousOn (rr' i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr' i 0) {p : ℝ} (hp : 0 ≤ p) :
    apCurve rr' p ≤ ∑ i, p * sellQuantile (rr' i) p := by
  unfold apCurve
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (one_sub_prod_le_sum _
    fun i => (sellQuantile_mem (hc i) (h0 i) p).1) hp

/-- **Uniform high-price tail bound under uniform curve convergence.** For curves `rr i`
continuous on `[0, 1]` with `∑ i, rr i 0 < 1` and families `R Δ i` continuous on `[0, 1]` with
`0 ≤ R Δ i 0` converging uniformly to `rr i` on `[0, 1]` along filter `l`, there exists `M > 0`
such that eventually `apCurve (R Δ) p < 1` for every `p ≥ M`. -/
theorem eventually_tail (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (htail : ∑ i, rr i 0 < 1) {l : Filter ℝ}
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in l, ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hR0 : ∀ Δ i, 0 ≤ R Δ i 0) (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1)) :
    ∃ M > 0, ∀ᶠ Δ in l, ∀ p ≥ M, apCurve (R Δ) p < 1 := by
  set gap := 1 - ∑ i, rr i 0
  have hgap : 0 < gap := by simp only [gap]; linarith
  set η := gap / (3 * (N + 1))
  have hη : 0 < η := by positivity
  -- continuity at `0`, uniformly over the finitely many buyers
  have hev : ∀ᶠ q in 𝓝[Icc 0 1] (0 : ℝ), ∀ i, rr i q < rr i 0 + η :=
    eventually_all.mpr fun i => ((hc i) 0 ⟨le_rfl, zero_le_one⟩).eventually
      (gt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδq⟩ := hev
  -- a bound for the curves
  have hB : ∀ i, ∃ B, ∀ q ∈ Icc (0 : ℝ) 1, rr i q ≤ B := fun i => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc i)
    exact ⟨C, fun q hq => (le_abs_self _).trans (hC q hq)⟩
  choose B hBq using hB
  set Bm := ∑ i, |B i| + 1
  have hBm : ∀ i, B i + η ≤ Bm + η := fun i => by
    have : |B i| ≤ ∑ j, |B j| := Finset.single_le_sum (f := fun j => |B j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    simp only [Bm]; linarith [le_abs_self (B i)]
  have hBm0 : 0 < Bm + η := by
    have : 0 ≤ ∑ j, |B j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    simp only [Bm]; linarith
  refine ⟨2 * (Bm + η) / δ, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr fun i => hR i η hη] with Δ hΔ p hp
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hsell : ∀ i, p * sellQuantile (R Δ i) p ≤ rr i 0 + 2 * η := by
    intro i
    set q := sellQuantile (R Δ i) p
    have hq : q ∈ sellSet (R Δ i) p := sellQuantile_mem (hRc Δ i) (hR0 Δ i) p
    have hRq : R Δ i q < rr i q + η := by
      have := hΔ i q hq.1; rw [abs_lt] at this; linarith
    have hqB : p * q ≤ Bm + η := by linarith [hq.2, hBq i q hq.1, hBm i]
    have hqδ : q < δ := by
      rw [ge_iff_le, div_le_iff₀ hδ] at hp
      by_contra hge
      push Not at hge
      have : p * δ ≤ p * q := mul_le_mul_of_nonneg_left hge hp0.le
      nlinarith
    have hr0 : rr i q < rr i 0 + η := hδq (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1.1]; exact hqδ) hq.1 i
    linarith [hq.2]
  calc apCurve (R Δ) p ≤ ∑ i, p * sellQuantile (R Δ i) p :=
        apCurve_le_sum _ (hRc Δ) (hR0 Δ) hp0.le
    _ ≤ ∑ i, (rr i 0 + 2 * η) := Finset.sum_le_sum fun i _ => hsell i
    _ = ∑ i, rr i 0 + N * (2 * η) := by rw [Finset.sum_add_distrib]; simp
    _ < 1 := by
        have hN : (N : ℝ) * (2 * η) ≤ 2 * gap / 3 := by
          simp only [η]
          rw [show (N : ℝ) * (2 * (gap / (3 * (N + 1)))) = 2 * gap / 3 * (N / (N + 1)) by
            field_simp]
          have : (N : ℝ) / (N + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
        simp only [gap] at hN ⊢
        linarith

/-- **Feasibility of small uniform curve perturbations.** For curves `rr i` continuous on `[0,
1]` with `0 ≤ rr i 0`, `∑ i, rr i 0 < 1`, `v₀ > 0` with `apCurve rr p < 1` for all `p ≥ v₀`, and
families `R Δ i` continuous on `[0, 1]` with `0 ≤ R Δ i 0` converging uniformly to `rr i` as `Δ
→ 0⁺` such that eventually `apCurve (R Δ) p ≤ 1` for all `p ∈ (1, v₀]`, eventually `apCurve (R
Δ) p ≤ 1` for every `p > 1`. -/
theorem eventually_raise_feasible (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0)
    (htail : ∑ i, rr i 0 < 1) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hstrict : ∀ p ≥ v₀, apCurve rr p < 1)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hR0 : ∀ Δ i, 0 ≤ R Δ i 0) (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1))
    (hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₀ → apCurve (R Δ) p ≤ 1) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → apCurve (R Δ) p ≤ 1 := by
  obtain ⟨M, hM0, hM⟩ := eventually_tail hc htail hR hR0 hRc
  -- the middle range `[v₀, M]`
  have hmid : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc v₀ M, apCurve (R Δ) p ≤ 1 := by
    by_contra hne
    rw [not_eventually] at hne
    obtain ⟨Δs, hΔs, hbad⟩ := exists_seq_forall_of_frequently hne
    have hbad' : ∀ n, ∃ p ∈ Icc v₀ M, 1 < apCurve (R (Δs n)) p := fun n => by
      have := hbad n
      push Not at this
      obtain ⟨p, hp, h⟩ := this
      exact ⟨p, hp, h⟩
    choose ps hps hps1 using hbad'
    obtain ⟨pstar, hpstar, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc v₀ M) hps
    rw [closure_Icc] at hpstar
    have hv : 0 < pstar := lt_of_lt_of_le hv₀ hpstar.1
    have hgap : 0 < 1 - apCurve rr pstar := by linarith [hstrict pstar hpstar.1]
    have hΔφ : Tendsto (Δs ∘ φ) atTop (𝓝[>] (0 : ℝ)) := hΔs.comp hφ.tendsto_atTop
    have hev := eventually_apCurve_lt (l := atTop) (R := fun n => R ((Δs ∘ φ) n))
      (P := ps ∘ φ) hc h0 (fun i ε hε => hΔφ.eventually (hR i ε hε)) (fun n i => hR0 _ i)
      (fun n i => hRc _ i) hv hlim hgap
    obtain ⟨n, hn⟩ := hev.exists
    have := hps1 (φ n)
    simp only [Function.comp] at hn
    linarith
  filter_upwards [hM, hmid, hloc] with Δ h1 h2 h3 p hp
  rcases le_or_gt p v₀ with hpv | hpv
  · exact h3 p hp hpv
  · rcases le_or_gt p M with hpM | hpM
    · exact h2 p ⟨hpv.le, hpM⟩
    · exact (h1 p hpM.le).le

end Raise

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
