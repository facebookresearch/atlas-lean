/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Testing convergence outside finite-measure sets by probability densities

Uniformly vanishing probability densities put asymptotically zero mass on every fixed set of
finite measure. In a sigma-finite space, an infinite-measure set instead supports a sequence of
such densities all of whose mass stays in that set.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace MathlibExt.DiluteDensity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Dilute probability densities.** Each density is nonnegative and has integral one with
respect to $\mu$, and the sequence converges uniformly to zero on the entire space.

Source: proved here. -/
@[expose] def IsDilute (μ : Measure X) (ρ : ℕ → X → ℝ) : Prop :=
  (∀ n x, 0 ≤ ρ n x) ∧ (∀ n, ∫ x, ρ n x ∂μ = 1) ∧ TendstoUniformly ρ 0 atTop

private lemma integrable_density {ρ : ℕ → X → ℝ} (h : IsDilute μ ρ) (n : ℕ) :
    Integrable (ρ n) μ := Integrable.of_integral_ne_zero (by rw [h.2.1 n]; exact one_ne_zero)

private lemma finite_mass {s : Set X} (hs : MeasurableSet s) (hμ : μ s < ∞)
    {ρ : ℕ → X → ℝ} (h : IsDilute μ ρ) : Tendsto (fun n ↦ ∫ x in s, ρ n x ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε he
  let c := ε/(μ.real s + 1)
  have hs0 : 0 ≤ μ.real s := ENNReal.toReal_nonneg
  have hc : 0 < c := div_pos he (by linarith)
  filter_upwards [Metric.tendstoUniformly_iff.mp h.2.2 c hc] with n hn
  have hb : (∫ x in s, ρ n x ∂μ) ≤ ∫ _ in s, c ∂μ := by
    apply setIntegral_mono_on (integrable_density h n).integrableOn (integrableOn_const hμ.ne) hs
    intro x _; have H := hn x; simpa [Real.dist_eq, abs_of_nonneg (h.1 n x)] using H.le
  rw [setIntegral_const, smul_eq_mul] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ h.1 n x)]
  apply hb.trans_lt
  have H : (μ.real s + 1)*c = ε := by dsimp [c]; field_simp
  linarith

private lemma supported {s : Set X} [SigmaFinite μ] (hs : MeasurableSet s) (hμ : μ s = ∞) :
    ∃ ρ : ℕ → X → ℝ, IsDilute μ ρ ∧ ∀ n x, x ∉ s → ρ n x = 0 := by
  classical
  have sets (n : ℕ) := Measure.exists_subset_measure_lt_top (μ := μ) hs
    (r := ENNReal.ofReal ((n : ℝ)+1)) (by rw [hμ]; exact ENNReal.ofReal_lt_top)
  choose t hm sub large fin using sets
  have mass (n : ℕ) : (n : ℝ)+1 < μ.real (t n) := by
    have H := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (fin n).ne).mpr (large n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at H
  have pos (n : ℕ) : 0 < μ.real (t n) := lt_trans (by positivity) (mass n)
  let ρ (n : ℕ) := (t n).indicator fun _ ↦ 1 / μ.real (t n)
  refine ⟨ρ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n x; by_cases hx : x ∈ t n <;> simp [ρ, hx, (pos n).le]
  · intro n; dsimp [ρ]; rw [integral_indicator (hm n), setIntegral_const, smul_eq_mul]
    field_simp [(pos n).ne']
  · rw [Metric.tendstoUniformly_iff]; intro ε he
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt he
    filter_upwards [eventually_ge_atTop N] with n hn x
    by_cases hx : x ∈ t n
    · simp only [ρ, indicator_of_mem hx, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos (one_div_pos.mpr (pos n))]
      exact (one_div_le_one_div_of_le (by positivity) (show (N : ℝ)+1 ≤ μ.real (t n) from
        (show (N : ℝ)+1 ≤ (n : ℝ)+1 by exact_mod_cast Nat.add_le_add_right hn 1).trans
          (mass n).le)).trans_lt hN
    · simpa [ρ,hx] using he
  · intro n x hx; exact indicator_of_notMem (fun H ↦ hx (sub n H)) _

/-- **Dilute densities detect exactly the measurable sets of finite mass.**
On a sigma-finite measure space, a measurable set $S$ has finite measure if and only if every
uniformly vanishing sequence of nonnegative probability densities assigns $S$ mass tending
to zero.

Source: proved here. -/
theorem finite_iff_mass_vanishes [SigmaFinite μ] {s : Set X} (hs : MeasurableSet s) :
    μ s < ∞ ↔ ∀ ρ : ℕ → X → ℝ, IsDilute μ ρ →
      Tendsto (fun n ↦ ∫ x in s, ρ n x ∂μ) atTop (𝓝 0) := by
  refine ⟨fun h _ hd ↦ finite_mass hs h hd, ?_⟩
  intro H; by_contra! h
  obtain ⟨ρ, hd, supp⟩ := supported hs (top_unique h)
  have mass (n : ℕ) : ∫ x in s, ρ n x ∂μ = 1 := by
    rw [← integral_indicator hs]; convert hd.2.1 n using 2
    funext x; by_cases hx : x ∈ s <;> simp [hx, supp n x]
  have Z := H ρ hd; simp_rw [mass] at Z
  have eq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds Z
  norm_num at eq

private lemma weighted_integrable {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) {ρ : ℕ → X → ℝ} (hd : IsDilute μ ρ) (n : ℕ) :
    Integrable (fun x ↦ f x * ρ n x) μ :=
  (integrable_density hd n).bdd_mul hf.aestronglyMeasurable (.of_forall hb)

/-- **Upper bounds outside finite-measure sets are detected by dilute probability averages.**
Let $f$ be a bounded measurable real function on a sigma-finite measure space and let $a$ be
real. The sets $\{f\ge b\}$ all have finite measure for $b>a$ exactly when every dilute
sequence of probability densities gives averages of $f$ eventually below each $b>a$.

Source: proved here. -/
theorem upper_test_iff [SigmaFinite μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (a : ℝ) :
    (∀ b > a, μ {x | b ≤ f x} < ∞) ↔ ∀ ρ : ℕ → X → ℝ, IsDilute μ ρ →
      ∀ b > a, ∀ᶠ n in atTop, (∫ x, f x * ρ n x ∂μ) < b := by
  classical
  constructor
  · intro small ρ hd b hba
    let c := (a+b)/2
    let s := {x | c ≤ f x}
    let k := |M| + |c| + 1
    have hc : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hms : MeasurableSet s := measurableSet_le measurable_const hf
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have H := (finite_mass hms (small c hc) hd).const_mul k
    rw [mul_zero] at H
    filter_upwards [H.eventually_lt_const (sub_pos.mpr hcb)] with n hn
    have I := integrable_density hd n
    have B : (∫ x, f x * ρ n x ∂μ) ≤
        ∫ x, c * ρ n x + k * s.indicator (ρ n) x ∂μ := by
      apply integral_mono (weighted_integrable hf hb hd n)
        ((I.const_mul c).add ((I.indicator hms).const_mul k))
      intro x; change f x * ρ n x ≤ c * ρ n x + k * s.indicator (ρ n) x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]; rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (hd.1 n x)
        dsimp [k]; linarith [le_abs_self (f x), hb x, le_abs_self M, neg_le_abs c]
      · rw [indicator_of_notMem hx, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (not_le.mp hx).le (hd.1 n x)
    rw [integral_add (I.const_mul c) ((I.indicator hms).const_mul k), integral_const_mul,
      integral_const_mul, integral_indicator hms, hd.2.1 n, mul_one] at B
    linarith
  · intro allρ b hba; by_contra! inf
    obtain ⟨ρ, hd, supp⟩ := supported (measurableSet_le measurable_const hf) (top_unique inf)
    obtain ⟨n, hn⟩ := (allρ ρ hd b hba).exists
    have B : (∫ x, b * ρ n x ∂μ) ≤ ∫ x, f x * ρ n x ∂μ := by
      apply integral_mono ((integrable_density hd n).const_mul b) (weighted_integrable hf hb hd n)
      intro x; change b * ρ n x ≤ f x * ρ n x; by_cases hx : b ≤ f x
      · exact mul_le_mul_of_nonneg_right hx (hd.1 n x)
      · rw [supp n x hx]; simp
    rw [integral_const_mul, hd.2.1 n, mul_one] at B; exact hn.not_ge B

/-- **Dilute probability averages test limits outside finite-measure exceptions.**
A bounded measurable real function $f$ on a sigma-finite measure space has limit $a$ outside
finite-measure exceptions if and only if its averages against every uniformly vanishing
sequence of probability densities tend to $a$. The exceptional set may depend on the tolerance.

Source: proved here. -/
theorem cofinite_limit_iff [SigmaFinite μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (a : ℝ) : Tendsto f μ.cofinite (𝓝 a) ↔
      ∀ ρ : ℕ → X → ℝ, IsDilute μ ρ → Tendsto (fun n ↦ ∫ x, f x * ρ n x ∂μ) atTop (𝓝 a) := by
  have equiv (g : X → ℝ) (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) (z : ℝ) :
      (∀ b > z, ∀ᶠ x in μ.cofinite, g x < b) ↔ ∀ ρ : ℕ → X → ℝ, IsDilute μ ρ →
        ∀ b > z, ∀ᶠ n in atTop, (∫ x, g x * ρ n x ∂μ) < b := by
    rw [← upper_test_iff hg hM z]; apply forall_congr'; intro b; apply forall_congr'; intro _
    change {x | g x < b} ∈ μ.cofinite ↔ _
    rw [Measure.mem_cofinite]; simp [Set.compl_ofPred]
  have pos := equiv f hf hb a
  have neg := equiv (fun x ↦ -f x) hf.neg (fun x ↦ by simpa only [abs_neg] using hb x) (-a)
  constructor
  · intro H ρ hd; apply tendsto_order.mpr
    refine ⟨fun b h ↦ ?_, pos.mp (tendsto_order.mp H).2 ρ hd⟩
    have L := neg.mp (tendsto_order.mp H.neg).2 ρ hd (-b) (neg_lt_neg h)
    simpa only [neg_mul, integral_neg, neg_lt_neg_iff] using L
  · intro H; apply tendsto_order.mpr
    refine ⟨fun b h ↦ ?_, pos.mpr (fun ρ hd ↦ (tendsto_order.mp (H ρ hd)).2)⟩
    have L := neg.mpr (fun ρ hd c hc ↦ by
      have lo := (tendsto_order.mp (H ρ hd)).1 (-c) (by linarith)
      simpa only [neg_mul, integral_neg, neg_lt] using lo) (-b) (neg_lt_neg h)
    simpa only [neg_lt_neg_iff] using L

end MathlibExt.DiluteDensity
