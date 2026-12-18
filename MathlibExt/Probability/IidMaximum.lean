/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maxima of independent, identically distributed samples

The distribution of a finite maximum is a product. For a moving cutoff we compare the
expected number of exceedances with the negative logarithm of that product. Only eventual
positivity is needed, so cutoffs below the support at finitely many indices cause no problem.
-/

@[expose] public section

universe u

open MeasureTheory ProbabilityTheory Filter Topology

namespace MathlibExt.Probability.IidMaximumWanted

/-- **The exact law of a sample maximum.** Let `X 1, …, X n` (indexed by `Fin n`, `n ≥ 1`) be
mutually independent real random variables, each with the distribution of the first, so they
share the distribution function `F t = P(X₁ ≤ t)`. For the maximum `M_n = ⨆ i, X i` and every
real `t`, `P(M_n ≤ t) = F t ^ n`. Consequently, for a centering `b` and a scale `a > 0`,
`P((M_n - b) / a ≤ x) = F (b + a x) ^ n` for every real `x`.

Source: R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg slides, June
2008, slides 4–5 (“Classical Extreme Value Theory” and “Extremal Types Theorem”),
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem iid_maximum_cdf {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P) :
    (∀ t : ℝ, P.real {ω | ⨆ i, X i ω ≤ t} = P.real {ω | X ⟨0, hn⟩ ω ≤ t} ^ n) ∧
      ∀ (b a : ℝ), 0 < a → ∀ x : ℝ,
        P.real {ω | ((⨆ i, X i ω) - b) / a ≤ x} = P.real {ω | X ⟨0, hn⟩ ω ≤ b + a * x} ^ n := by
  let i₀ : Fin n := ⟨0, hn⟩
  let : Nonempty (Fin n) := ⟨i₀⟩
  have law (t : ℝ) : P.real {ω | ⨆ i, X i ω ≤ t} = P.real {ω | X i₀ ω ≤ t} ^ n := by
    have event : {ω | ⨆ i, X i ω ≤ t} = ⋂ i ∈ Finset.univ, X i ⁻¹' Set.Iic t := by
      ext ω
      simp [ciSup_le_iff (Finite.bddAbove_range (fun i => X i ω))]
    have same (i : Fin n) : P (X i ⁻¹' Set.Iic t) = ENNReal.ofReal (P.real {ω | X i₀ ω ≤ t}) := by
      rw [← Measure.map_apply (hX i) measurableSet_Iic, (hident i).map_eq,
        Measure.map_apply (hX i₀) measurableSet_Iic, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P _)]
      rfl
    rw [event, measureReal_def, hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ => Set.Iic t) (fun _ _ => measurableSet_Iic)]
    simp only [same, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal measureReal_nonneg]
  refine ⟨law, fun b a ha x => ?_⟩
  rw [← law (b + a * x)]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, div_le_iff₀ ha, sub_le_iff_le_add, mul_comm x a, add_comm b]

-- The tangent inequality for log, applied to both p and its reciprocal.
private lemma log_bounds {p : ℝ} (hp : 0 < p) (n : ℕ) :
    p * (-Real.log (p ^ n)) ≤ (n : ℝ) * (1 - p) ∧
      (n : ℝ) * (1 - p) ≤ -Real.log (p ^ n) := by
  rw [Real.log_pow]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hinv
  have h := mul_le_mul_of_nonneg_left hinv hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at h
  constructor
  · rw [show p * (-(n * Real.log p)) = (n : ℝ) * (p * -Real.log p) by ring]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  · rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hp])
      (Nat.cast_nonneg n)

private lemma cutoff_iff (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    Tendsto (fun n => p n ^ n) atTop (𝓝 (Real.exp (-τ))) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop (𝓝 τ) := by
  let d (n : ℕ) := (n : ℝ) * (1 - p n)
  let r (n : ℕ) := -Real.log (p n ^ n)
  have dn (n : ℕ) : 0 ≤ d n := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hp n).2)
  have recover (hd : Tendsto (fun n => d n / n) atTop (𝓝 0)) :
      Tendsto p atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [d, mul_div_cancel_left₀ _ hn', sub_sub_cancel]
  constructor
  · intro h
    have pos : ∀ᶠ n in atTop, 0 < p n := by
      filter_upwards [h.eventually (lt_mem_nhds (Real.exp_pos _)), eventually_gt_atTop 0]
        with n hpow hn
      exact lt_of_le_of_ne (hp n).1 fun he => by
        simp [← he, zero_pow hn.ne'] at hpow
    have hr : Tendsto r atTop (𝓝 τ) := by
      simpa only [r, Real.log_exp, neg_neg] using (h.log (Real.exp_pos _).ne').neg
    have h1 := recover (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hr.div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun n => div_nonneg (dn n) (Nat.cast_nonneg n))
      (pos.mono fun n hpn => div_le_div_of_nonneg_right (log_bounds hpn n).2 (Nat.cast_nonneg n)))
    have lower := (tendsto_const_nhds (x := (0 : ℝ))).max (h1.mul hr)
    rw [one_mul, max_eq_right hτ] at lower
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower hr
      (pos.mono fun n hpn => max_le (dn n) (log_bounds hpn n).1)
      (pos.mono fun n hpn => (log_bounds hpn n).2)
  · intro h
    have h1 := recover (h.div_atTop tendsto_natCast_atTop_atTop)
    have pos := h1.eventually (lt_mem_nhds zero_lt_one)
    have upper := h.div h1 one_ne_zero
    rw [div_one] at upper
    have hr : Tendsto r atTop (𝓝 τ) := tendsto_of_tendsto_of_tendsto_of_le_of_le' h upper
      (pos.mono fun n hpn => (log_bounds hpn n).2)
      (pos.mono fun n hpn => (le_div_iff₀' hpn).mpr (log_bounds hpn n).1)
    refine (Real.continuous_exp.continuousAt.tendsto.comp hr.neg).congr' ?_
    filter_upwards [pos] with n hn
    exact (congrArg Real.exp (neg_neg (Real.log (p n ^ n)))).trans
      (Real.exp_log (pow_pos hn n))

/-- **A moving cutoff for an IID maximum.** Let `X 0, X 1, …` be mutually independent real
random variables, each with the distribution of `X 0`, whose distribution function is
`F t = P(X 0 ≤ t)`, and let `M_n` be the maximum of the first `n` of them. For every sequence of
real cutoffs `t n` and every finite `τ ≥ 0`, `P(M_n ≤ t n) → e^{-τ}` if and only if
`n (1 - F (t n)) → τ`. (The term `n = 0`, an empty maximum, does not affect either limit.)

Source: M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes*,
preprint 1987 no. 5, Institute of Mathematical Statistics, University of Copenhagen, §1.2,
Lemma 1.2.2, equations (1.2.2)–(1.2.3); R. A. Davis, *Extreme Value Theory in Time Series
Analysis*, Strasbourg slides, June 2008, slide 4,
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem iid_maximum_tendsto_exp_neg_iff {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (t : ℕ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    Tendsto (fun n : ℕ => P.real {ω | ⨆ i : Fin n, X i ω ≤ t n}) atTop (𝓝 (Real.exp (-τ))) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - P.real {ω | X 0 ω ≤ t n})) atTop (𝓝 τ) := by
  let p (n : ℕ) := P.real {ω | X 0 ω ≤ t n}
  have law : (fun n : ℕ => P.real {ω | ⨆ i : Fin n, X i ω ≤ t n}) =ᶠ[atTop]
      fun n => p n ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (iid_maximum_cdf P n hn (fun i => X i.val) (fun i => hX i.val)
      (hind.precomp Fin.val_injective) (fun i => hident i.val)).1 (t n)
  refine (tendsto_congr' law).trans (cutoff_iff p (fun n => ⟨measureReal_nonneg, ?_⟩) τ hτ)
  simp [p]

end MathlibExt.Probability.IidMaximumWanted
