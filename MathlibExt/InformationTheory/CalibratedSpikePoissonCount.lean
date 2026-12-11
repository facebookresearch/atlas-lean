/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BinomialPoissonLimit
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace InformationTheory

private theorem spike_divergence_identity (q m : ℝ) (hm : 1 < m) :
    q * Real.log (q * m) + (1 - q) * Real.log ((1 - q) / (1 - 1 / m)) =
      q * Real.log m - Real.binEntropy q - (1 - q) * Real.log (1 - 1 / m) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hb : 0 < 1 - 1 / m := sub_pos.mpr ((div_lt_one hm0).mpr hm)
  have hmul (x y : ℝ) (hy : y ≠ 0) :
      x * Real.log (x * y) = x * Real.log x + x * Real.log y := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_mul hx hy]; ring
  have hdiv (x y : ℝ) (hy : y ≠ 0) :
      x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_div hx hy]; ring
  rw [hmul q m hm0.ne', hdiv (1 - q) _ hb.ne',
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  ring

/-- **Hit counts for divergence-calibrated narrow cells.**
At stage $n$,
a distinguished cell has uniform reference mass $1/m_n$ and channel-row
mass $p_n$. The row has constant density on the cell and on its complement.
Suppose $\log(m_n)/n\to R>0$ and its divergence from the reference tends
to $\rho R$ nats. Then $np_n\to\rho$. For every fixed $k$, the probability
of exactly $k$ hits in $n$ independent row draws converges to the
corresponding Poisson mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§22.2, (22.8)–(22.9), p. 427, and the binomial-to-Poisson display on p. 428.
The source uses fixed divergence $C$ and logarithmic cell-count growth
$2C$ to obtain Poisson intensity $1/2$. The statement with convergent
divergence and general positive growth rate is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem calibrated_spike_poisson_count (m : ℕ → ℕ) (p : ℕ → I)
    (R : ℝ) (ρ : ℝ≥0) (hR : 0 < R) (hm : ∀ n, 1 < m n)
    (hrate : Tendsto (fun n : ℕ => Real.log (m n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    (hcal : Tendsto (fun n : ℕ =>
      (p n : ℝ) * Real.log ((p n : ℝ) * (m n : ℝ)) +
        (1 - (p n : ℝ)) * Real.log ((1 - (p n : ℝ)) / (1 - 1 / (m n : ℝ))))
      atTop (𝓝 ((ρ : ℝ) * R))) :
    Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 (ρ : ℝ)) ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ => (binomial n (p n)).real {k})
        atTop (𝓝 ((poissonMeasure ρ).real {k})) := by
  let q (n : ℕ) : ℝ := p n
  let L (n : ℕ) := Real.log (m n : ℝ)
  let b (n : ℕ) := 1 - 1 / (m n : ℝ)
  let D (n : ℕ) := q n * Real.log (q n * (m n : ℝ)) +
    (1 - q n) * Real.log ((1 - q n) / b n)
  have hd : Tendsto D atTop (𝓝 ((ρ : ℝ) * R)) := hcal
  have hrate' : Tendsto (fun n : ℕ => L n / (n : ℝ)) atTop (𝓝 R) := hrate
  have hm' (n : ℕ) : (1 : ℝ) < (m n : ℝ) := by exact_mod_cast hm n
  have hlpos (n : ℕ) : 0 < L n := Real.log_pos (hm' n)
  have hbpos (n : ℕ) : 0 < b n :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans (hm' n))).mpr (hm' n))
  have hid (n : ℕ) :
      D n = q n * L n - Real.binEntropy (q n) - (1 - q n) * Real.log (b n) :=
    spike_divergence_identity _ _ (hm' n)
  have hL : Tendsto L atTop atTop := by
    have hs : Tendsto (fun n : ℕ => (n : ℝ) * (R / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hR)
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [hs.eventually_ge_atTop u,
      hrate'.eventually (Ioi_mem_nhds (half_lt_self hR)),
      eventually_gt_atTop (0 : ℕ)] with n hn hr hn0
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hx := (lt_div_iff₀ hn').mp (show R / 2 < L n / (n : ℝ) from hr)
    linarith
  have hM : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [hL.eventually_ge_atTop u] with n hn
    have ht := Real.log_le_sub_one_of_pos (zero_lt_one.trans (hm' n))
    change u ≤ Real.log (m n : ℝ) at hn
    linarith
  have hq : Tendsto q atTop (𝓝 0) := by
    have hu : Tendsto (fun n => (D n + Real.log 2) / L n) atTop (𝓝 0) :=
      (hd.add (tendsto_const_nhds (x := Real.log 2))).div_atTop hL
    refine squeeze_zero' (.of_forall fun n => (p n).property.1) ?_ hu
    refine Eventually.of_forall fun n => (le_div_iff₀ (hlpos n)).mpr ?_
    have hb1 : b n ≤ 1 := sub_le_self _ (by positivity)
    have hneg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (p n).property.2)
      (Real.log_nonpos (hbpos n).le hb1)
    have hH : Real.binEntropy (q n) ≤ Real.log 2 := Real.binEntropy_le_log_two
    change (1 - q n) * Real.log (b n) ≤ 0 at hneg
    linarith only [hid n, hneg, hH]
  have hH : Tendsto (fun n => Real.binEntropy (q n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.binEntropy_zero] using
      (Real.binEntropy_continuous.tendsto 0).comp hq
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa only [b, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hM)
  have hlogb : Tendsto (fun n => Real.log (b n)) atTop (𝓝 0) := by
    simpa using hb.log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hcomp : Tendsto (fun n => 1 - q n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq
  have hpL : Tendsto (fun n => q n * L n) atTop (𝓝 ((ρ : ℝ) * R)) := by
    have h := (hd.add hH).add (hcomp.mul hlogb)
    have h' : Tendsto (fun n => D n + Real.binEntropy (q n) +
        (1 - q n) * Real.log (b n)) atTop (𝓝 ((ρ : ℝ) * R)) := by
      simpa only [one_mul, add_zero] using h
    exact h'.congr fun n => by rw [hid]; ring
  have hNp : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop (𝓝 (ρ : ℝ)) := by
    have h := hpL.div hrate' hR.ne'
    rw [mul_div_cancel_right₀ _ hR.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (q n * L n) / (L n / (n : ℝ)) = (n : ℝ) * q n
    field_simp [(hlpos n).ne', hn']
  exact ⟨hNp, fun k => tendsto_binomial_real_singleton_poisson
    (N := fun n : ℕ => n) (p := p) (r := ρ) hq hNp k⟩

end InformationTheory
