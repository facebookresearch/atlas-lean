/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WaldInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Expected stopping times of order $\log(1/\delta)$ from summable tails

A family of random times $\tau_\delta$ whose tails beyond the time where
$\log(C t / \delta) < t r$ are bounded by a summable sequence, for every $r < I$, is almost
surely finite, has finite expectation, and satisfies
$\limsup_{\delta \to 0^+} \mathbb{E}[\tau_\delta] / \log(1/\delta) \le 1 / I$.

## Main statements

* `MathlibExt.Probability.Statistics.ae_lt_top_of_summable_tail`
* `MathlibExt.Probability.Statistics.lintegral_lt_top_of_summable_tail`
* `MathlibExt.Probability.Statistics.eventually_lintegral_div_log_le_of_summable_tail`
* `MathlibExt.Probability.Statistics.isBoundedUnder_lintegral_div_log_of_summable_tail`
* `MathlibExt.Probability.Statistics.limsup_lintegral_div_log_le_of_summable_tail`

## References

* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
  Annual Conference on Learning Theory, PMLR 49:998–1027 (2016), Theorem 14 and Appendix D.1.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MathlibExt.Probability.Statistics

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma els_eventually_log_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, Real.log (C * t) < ε * t := by
  have hc : 0 < ε / 2 := by linarith
  have h1 := Real.isLittleO_log_id_atTop.bound hc
  have h2 : ∀ᶠ x : ℝ in atTop, |Real.log C| / (ε / 2) < x := eventually_gt_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and h3))] with t ht
  obtain ⟨ha, hb, hc1⟩ := ht
  have ht0 : (0 : ℝ) < t := by linarith
  rw [Real.log_mul hC.ne' ht0.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos ht0] at ha
  have hb' : |Real.log C| < ε / 2 * t := by
    rwa [div_lt_iff₀ hc, mul_comm] at hb
  linarith [le_abs_self (Real.log C), le_abs_self (Real.log (t : ℝ))]

private lemma els_tail_bound (τ : ℝ → Ω → WithTop ℕ) {C I : ℝ} (hC : 0 < C)
    (htail : ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < τ δ ω} ≤ b t)
    {r' : ℝ} (hr' : 0 < r') (hr'I : r' < I) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧ ∃ T : ℕ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ, T + ⌈Real.log (1 / δ) / r'⌉₊ ≤ t →
        P {ω | (t : WithTop ℕ) < τ δ ω} ≤ ENNReal.ofReal (b t) := by
  have hr0 : 0 < (r' + I) / 2 := by linarith
  have hrI : (r' + I) / 2 < I := by linarith
  obtain ⟨b, hb0, hbs, hev⟩ := htail ((r' + I) / 2) hr0 hrI
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hev
  obtain ⟨T1, hT1⟩ :=
    eventually_atTop.1 (els_eventually_log_lt (ε := (r' + I) / 2 - r') hC (by linarith))
  refine ⟨b, hb0, hbs, max T0 (max T1 1), fun δ hδ t ht => ?_⟩
  have htT : max T0 (max T1 1) ≤ t := le_trans (Nat.le_add_right _ _) ht
  have ht0 : T0 ≤ t := le_trans (le_max_left _ _) htT
  have ht1 : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htT
  have ht1' : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htT
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1'
  have hceil : Real.log (1 / δ) / r' ≤ t := by
    have h1 := Nat.le_ceil (Real.log (1 / δ) / r')
    have h2 : (⌈Real.log (1 / δ) / r'⌉₊ : ℝ) ≤ t := by
      exact_mod_cast le_trans (Nat.le_add_left _ _) ht
    linarith
  have hlogδ : Real.log (1 / δ) ≤ r' * t := by
    rw [div_le_iff₀ hr'] at hceil
    linarith
  have hlt : Real.log (C * t / δ) < (t : ℝ) * ((r' + I) / 2) := by
    have e : Real.log (C * t / δ) = Real.log (C * t) + Real.log (1 / δ) := by
      rw [Real.log_div (mul_pos hC htpos).ne' hδ.1.ne', one_div, Real.log_inv]
      ring
    rw [e]
    have h := hT1 t ht1
    nlinarith
  have hP := hT0 t ht0 δ hδ hlt
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hP

private lemma els_lintegral_le (τ : ℝ → Ω → WithTop ℕ) {C I : ℝ} (hC : 0 < C)
    (htail : ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < τ δ ω} ≤ b t)
    (hm : ∀ δ, 0 < δ → δ < 1 → Measurable (τ δ)) {r' : ℝ} (hr' : 0 < r') (hr'I : r' < I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P ≤ ENNReal.ofReal (K + Real.log (1 / δ) / r') := by
  obtain ⟨b, hb0, hbs, T, hT⟩ := els_tail_bound (P := P) τ hC htail hr' hr'I
  refine ⟨T + 1 + ∑' n, b n, add_nonneg (by positivity) (tsum_nonneg hb0), fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = T + ⌈Real.log (1 / δ) / r'⌉₊ := ⟨_, rfl⟩
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) < τ δ ω} := fun n =>
    (hm δ hδ.1 hδ.2) measurableSet_Ioi
  have hx : 0 ≤ Real.log (1 / δ) / r' :=
    div_nonneg (Real.log_nonneg (one_le_one_div hδ.1 hδ.2.le)) hr'.le
  calc ∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P
      = ∑' n : ℕ, P {ω | (n : WithTop ℕ) < τ δ ω} := MeasureTheory.lintegral_enat_eq_tsum P hmeas
    _ ≤ ∑' n : ℕ, ((if n < N then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (b n)) := by
        refine tsum_le_tsum fun n => ?_
        by_cases hn : n < N
        · rw [ite_eq_left hn]
          exact le_add_right prob_le_one
        · rw [ite_eq_right hn, zero_add]
          exact hT δ hδ n (hN ▸ not_lt.1 hn)
    _ = (N : ℝ≥0∞) + ENNReal.ofReal (∑' n, b n) := by
        rw [tsum_add, ENNReal.ofReal_tsum_of_nonneg hb0 hbs]
        congr 1
        rw [tsum_eq_sum (s := Finset.range N)]
        · rw [Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.1 hn)]
          simp
        · intro n hn
          rw [ite_eq_right (by simpa using hn)]
    _ ≤ ENNReal.ofReal (↑T + 1 + ∑' n, b n + Real.log (1 / δ) / r') := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _) (tsum_nonneg hb0)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := Nat.ceil_lt_add_one hx
        rw [hN]
        push_cast
        linarith

/-- **Almost-sure finiteness from summable tails.** Let $P$ be a probability measure, let
$(\tau_\delta)_{\delta \in \mathbb{R}}$ be random times with values in $\mathbb{N} \cup \{\infty\}$,
and let $C > 0$ and $I > 0$. Suppose that for every $r \in (0, I)$ there are nonnegative reals
$(b_t)_{t \in \mathbb{N}}$ with $\sum_t b_t < \infty$ such that, for all sufficiently large
$t \in \mathbb{N}$ and all $\delta \in (0, 1)$, the inequality $\log(C t / \delta) < t r$ implies
$P(\tau_\delta > t) \le b_t$. Then for every $\delta \in (0, 1)$, $\tau_\delta < \infty$ almost
surely.

Source: derived here as a technical step behind A. Garivier and E. Kaufmann, *Optimal Best Arm
Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory,
PMLR 49:998–1027 (2016), [publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf),
Theorem 14 (PDF p. 13) and the bound on $\mathbb{E}_\mu[\tau_\delta]$ by a sum of tail
probabilities in Appendix D.1 (PDF p. 29); the source does not state this general form. -/
theorem ae_lt_top_of_summable_tail (τ : ℝ → Ω → WithTop ℕ) {C I : ℝ} (hC : 0 < C) (hI : 0 < I)
    (htail : ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < τ δ ω} ≤ b t)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, τ δ ω < ⊤ := by
  obtain ⟨b, hb0, hbs, T, hT⟩ :=
    els_tail_bound (P := P) τ hC htail (r' := I / 2) (by linarith) (by linarith)
  rw [ae_iff]
  refine le_antisymm ?_ zero_le
  have hlim : Tendsto (fun t : ℕ => ENNReal.ofReal (b t)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hbs.tendsto_atTop_zero
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (T + ⌈Real.log (1 / δ) / (I / 2)⌉₊)] with t ht
  refine le_trans (measure_mono fun ω hω => ?_) (hT δ hδ t ht)
  have hω' : τ δ ω = ⊤ := by
    simpa only [Set.mem_ofPred_eq, not_lt, top_le_iff] using hω
  change (t : WithTop ℕ) < τ δ ω
  rw [hω']
  exact WithTop.coe_lt_top t

/-- **Finite expectation from summable tails.** Let $P$ be a probability measure, let
$(\tau_\delta)_{\delta \in \mathbb{R}}$ be random times with values in $\mathbb{N} \cup \{\infty\}$,
each $\tau_\delta$ with $\delta \in (0, 1)$ measurable, and let $C > 0$ and $I > 0$. Suppose that
for every $r \in (0, I)$ there are nonnegative reals $(b_t)_{t \in \mathbb{N}}$ with
$\sum_t b_t < \infty$ such that, for all sufficiently large $t \in \mathbb{N}$ and all
$\delta \in (0, 1)$, the inequality $\log(C t / \delta) < t r$ implies $P(\tau_\delta > t) \le b_t$.
Then for every $\delta \in (0, 1)$, $\mathbb{E}[\tau_\delta] < \infty$, the expectation being the
lower integral of $\tau_\delta$ in $[0, \infty]$, with the value $\infty$ where $\tau_\delta$ is
infinite.

Source: derived here as a technical step behind A. Garivier and E. Kaufmann, *Optimal Best Arm
Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory,
PMLR 49:998–1027 (2016), [publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf),
Theorem 14 (PDF p. 13) and the bound on $\mathbb{E}_\mu[\tau_\delta]$ by a sum of tail
probabilities in Appendix D.1 (PDF p. 29); the source does not state this general form. -/
theorem lintegral_lt_top_of_summable_tail (τ : ℝ → Ω → WithTop ℕ) {C I : ℝ} (hC : 0 < C)
    (hI : 0 < I)
    (htail : ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < τ δ ω} ≤ b t)
    (hm : ∀ δ, 0 < δ → δ < 1 → Measurable (τ δ)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P < ⊤ := by
  obtain ⟨K, -, hK⟩ :=
    els_lintegral_le (P := P) τ hC htail hm (r' := I / 2) (by linarith) (by linarith)
  exact lt_of_le_of_lt (hK δ hδ) ENNReal.ofReal_lt_top

/-- **Eventual bound on the normalized expected stopping time.** Let $P$ be a probability
measure, $C,I>0$, and $\tau_\delta$ measurable random times valued in $\mathbb N\cup\{\infty\}$
for $0<\delta<1$. Suppose that, for each $0<r<I$, a nonnegative summable sequence $b_t$ bounds
$P(\tau_\delta>t)$ for all sufficiently large $t$ and every such $\delta$ satisfying
$\log(Ct/\delta)<tr$. For each $a>1/I$, the ratio $\mathbb E[\tau_\delta]/\log(1/\delta)$
is at most $a$ for all sufficiently small positive $\delta$. The expectation is the finite
lower integral of the random time, read as a real number.

Source: derived here as a technical step behind A. Garivier and E. Kaufmann, *Optimal Best Arm
Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory,
PMLR 49:998–1027 (2016), [publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf),
Appendix D.1 (PDF p. 29); the source does not state this general form. -/
theorem eventually_lintegral_div_log_le_of_summable_tail (τ : ℝ → Ω → WithTop ℕ) {C I : ℝ}
    (hC : 0 < C) (hI : 0 < I)
    (htail : ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < τ δ ω} ≤ b t)
    (hm : ∀ δ, 0 < δ → δ < 1 → Measurable (τ δ)) {a : ℝ} (ha : I⁻¹ < a) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P).toReal / Real.log (1 / δ) ≤ a := by
  have ha0 : 0 < a := (inv_pos.2 hI).trans ha
  have hainv : a⁻¹ < I := by
    rwa [inv_lt_comm₀ ha0 hI]
  have hainv0 : 0 < a⁻¹ := inv_pos.2 ha0
  have hr'0 : 0 < (a⁻¹ + I) / 2 := by linarith
  have hr'I : (a⁻¹ + I) / 2 < I := by linarith
  have hgap : 1 / ((a⁻¹ + I) / 2) < a := by
    rw [div_lt_iff₀ hr'0]
    have h1 : a⁻¹ < (a⁻¹ + I) / 2 := by linarith
    calc (1 : ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha0.ne').symm
      _ < a * ((a⁻¹ + I) / 2) := mul_lt_mul_of_pos_left h1 ha0
  obtain ⟨K, hK0, hK⟩ := els_lintegral_le (P := P) τ hC htail hm hr'0 hr'I
  have hε0 : 0 < a - 1 / ((a⁻¹ + I) / 2) := by linarith
  have hsmall : Set.Ioo (0 : ℝ) (min 1 (Real.exp (-(K / (a - 1 / ((a⁻¹ + I) / 2))))))
      ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min one_pos (Real.exp_pos _))
  filter_upwards [hsmall] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδe : δ < Real.exp (-(K / (a - 1 / ((a⁻¹ + I) / 2)))) :=
    lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hL : K / (a - 1 / ((a⁻¹ + I) / 2)) < Real.log (1 / δ) := by
    rw [show Real.log (1 / δ) = -Real.log δ by rw [one_div, Real.log_inv]]
    have := Real.log_lt_log hδ0 hδe
    rw [Real.log_exp] at this
    linarith
  have hLpos : 0 < Real.log (1 / δ) := lt_of_le_of_lt (div_nonneg hK0 hε0.le) hL
  have hEr : (∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P).toReal
      ≤ K + Real.log (1 / δ) / ((a⁻¹ + I) / 2) :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg hK0 (div_nonneg hLpos.le hr'0.le))
      (hK δ ⟨hδ0, hδ1⟩)
  have hK' : K < (a - 1 / ((a⁻¹ + I) / 2)) * Real.log (1 / δ) := by
    rwa [div_lt_iff₀ hε0, mul_comm] at hL
  rw [div_le_iff₀ hLpos]
  calc (∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P).toReal
      ≤ K + Real.log (1 / δ) / ((a⁻¹ + I) / 2) := hEr
    _ = K + 1 / ((a⁻¹ + I) / 2) * Real.log (1 / δ) := by ring
    _ ≤ (a - 1 / ((a⁻¹ + I) / 2)) * Real.log (1 / δ)
        + 1 / ((a⁻¹ + I) / 2) * Real.log (1 / δ) := by linarith
    _ = a * Real.log (1 / δ) := by ring

/-- **Expected stopping time of order $\log(1/\delta)$ from summable tails.** Let $P$ be a
probability measure, let $(\tau_\delta)_{\delta \in \mathbb{R}}$ be random times with values in
$\mathbb{N} \cup \{\infty\}$, each $\tau_\delta$ with $\delta \in (0, 1)$ measurable, and let
$C > 0$ and $I > 0$. Suppose that for every $r \in (0, I)$ there are nonnegative reals
$(b_t)_{t \in \mathbb{N}}$ with $\sum_t b_t < \infty$ such that, for all sufficiently large
$t \in \mathbb{N}$ and all $\delta \in (0, 1)$, the inequality $\log(C t / \delta) < t r$ implies
$P(\tau_\delta > t) \le b_t$. Then
$\limsup_{\delta \to 0^+} \mathbb{E}[\tau_\delta] / \log(1/\delta) \le 1 / I$, where
$\mathbb{E}[\tau_\delta]$ is the lower integral of $\tau_\delta$ in $[0, \infty]$, which is
finite for $\delta \in (0, 1)$ under these hypotheses, read as a real number.

Source: derived here as a technical step behind A. Garivier and E. Kaufmann, *Optimal Best Arm
Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory,
PMLR 49:998–1027 (2016), [publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf),
Theorem 14 (PDF p. 13; states
$\limsup_{\delta \to 0} \mathbb{E}_\mu[\tau_\delta] / \log(1/\delta) \le \alpha T^*(\mu)$
for Chernoff's stopping rule with threshold $\log(r(t)/\delta)$, $r(t) = O(t^\alpha)$,
$\alpha \in [1, e/2]$, and C-Tracking or D-Tracking on an exponential family bandit model) and
the bound on $\mathbb{E}_\mu[\tau_\delta]$ by a sum of tail probabilities in Appendix D.1
(PDF p. 29); the source does not state this general form. -/
theorem limsup_lintegral_div_log_le_of_summable_tail (τ : ℝ → Ω → WithTop ℕ) {C I : ℝ}
    (hC : 0 < C) (hI : 0 < I)
    (htail : ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < τ δ ω} ≤ b t)
    (hm : ∀ δ, 0 < δ → δ < 1 → Measurable (τ δ)) :
    Filter.limsup (fun δ : ℝ => (∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P).toReal / Real.log (1 / δ))
      (𝓝[>] 0) ≤ I⁻¹ := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hcob : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun δ : ℝ => (∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P).toReal / Real.log (1 / δ)) := by
    refine isCoboundedUnder_le_of_eventually_le _ (x := 0) ?_
    filter_upwards [hmem] with δ hδ
    exact div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (one_le_one_div hδ.1 hδ.2.le))
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  exact limsup_le_of_le hcob
    (eventually_lintegral_div_log_le_of_summable_tail τ hC hI htail hm ha)

/-- **Boundedness of the normalized expected stopping time.** Let $P$ be a probability measure,
$C,I>0$, and $\tau_\delta$ measurable random times valued in $\mathbb N\cup\{\infty\}$ for
$0<\delta<1$. Suppose that for each $0<r<I$ the probabilities $P(\tau_\delta>t)$ have a
nonnegative summable upper bound in $t$, uniform for all large $t$ and all such $\delta$ with
$\log(Ct/\delta)<tr$. Then $\mathbb E[\tau_\delta]/\log(1/\delta)$ has a finite real upper bound
on some interval $0<\delta<\delta_0$.

Source: derived here as a technical step behind A. Garivier and E. Kaufmann, *Optimal Best Arm
Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory,
PMLR 49:998–1027 (2016), [publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf),
Appendix D.1 (PDF p. 29); the source does not state this general form. -/
theorem isBoundedUnder_lintegral_div_log_of_summable_tail (τ : ℝ → Ω → WithTop ℕ) {C I : ℝ}
    (hC : 0 < C) (hI : 0 < I)
    (htail : ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < τ δ ω} ≤ b t)
    (hm : ∀ δ, 0 < δ → δ < 1 → Measurable (τ δ)) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun δ : ℝ => (∫⁻ ω, ENat.toENNReal (τ δ ω) ∂P).toReal / Real.log (1 / δ)) :=
  isBoundedUnder_of_eventually_le
    (eventually_lintegral_div_log_le_of_summable_tail τ hC hI htail hm (lt_add_one I⁻¹))

end MathlibExt.Probability.Statistics
