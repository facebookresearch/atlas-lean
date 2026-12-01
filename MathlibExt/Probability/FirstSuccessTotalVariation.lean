/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FirstSuccessLaw
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Analysis.Complex.Exponential

import MathlibExt.Probability.TotalVariationMixture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Repeated simulation attempts with independent success coins

Suppose the successful-output submeasure of one attempt is `p` times a target probability law,
where `p ∈ [0,1]`. Each fresh independent draw contributes that submeasure weighted by the
probability that every previous draw failed. After `k` attempts, the total variation distance to
the target is at most the mass `(1 - p)^k` assigned to the fixed fallback on exhaustion. This
includes `p = 0` and `k = 0`, with no need to condition on a null event.
For a uniform guess from `m > 0` challenges, `p = 1 / m` and `n * m` fresh attempts suffice for
an `exp (-n)` bound, provided a successful attempt has the honest-view law.

## References

* ATLAS roadmap, *Repeated simulation attempts with independent success coins*: the bounded-retry
  statement and its proof sketch.
* Oded Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University Press
  (2001), Chapter 4 (zero knowledge).
* Shafi Goldwasser, Silvio Micali and Charles Rackoff, *The Knowledge Complexity of Interactive
  Proof Systems*, SIAM Journal on Computing 18(1) (1989), 186–208, Section 5, proof of Theorem 1
  (simulation by retrying). The fixed-budget, fixed-fallback inequality is the roadmap's version.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace MathlibExt.Probability.TotalVariationDistance

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma firstSuccessLaw_eq_mixture (a : Measure (Unit ⊕ Ω)) [IsProbabilityMeasure a]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (hp : p ∈ I) (d : Ω)
    (h : a.comap Sum.inr = ENNReal.ofReal p • μ) (k : ℕ) :
    firstSuccessLaw a d k =
      ENNReal.ofReal (1 - (1 - p) ^ k) • μ + ENNReal.ofReal ((1 - p) ^ k) • Measure.dirac d := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hq₁ : 1 - p ≤ 1 := sub_le_self _ hp.1
  have hmass := congrArg (fun ν : Measure Ω => ν univ) h
  rw [Measure.comap_apply _ Sum.inr_injective (fun _ hs => hs.inr_image) _ MeasurableSet.univ,
    image_univ, smul_apply, smul_eq_mul, measure_univ, mul_one] at hmass
  have hfail : a {Sum.inl ()} = ENNReal.ofReal (1 - p) := by
    have hcompl : (range (Sum.inr : Ω → Unit ⊕ Ω))ᶜ = {Sum.inl ()} := by
      ext x
      cases x <;> simp
    rw [← hcompl, prob_compl_eq_one_sub measurableSet_range_inr, hmass,
      ENNReal.ofReal_sub 1 hp.1, ENNReal.ofReal_one]
  induction k with
  | zero => simp [firstSuccessLaw_zero]
  | succ k ih =>
    have hk : 0 ≤ 1 - (1 - p) ^ k := sub_nonneg.mpr (pow_le_one₀ hq hq₁)
    simp only [firstSuccessLaw, h, hfail, ih, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_add hp.1 (mul_nonneg hq hk)]
    rw [pow_succ]
    have hcoeff : p + (1 - p) * (1 - (1 - p) ^ k) = 1 - (1 - p) ^ k * (1 - p) := by ring
    rw [hcoeff, mul_comm (1 - p) ((1 - p) ^ k)]

/-- **Repeated simulation attempts with independent success coins.** Let `a` be a probability
law for one attempt (`Sum.inl ()` is failure and `Sum.inr x` is success with output `x`). Let
$p \in [0,1]$ and let `μ` be a probability law on the output space. Assume the successful-output
submeasure is
$p\mu$: when $p>0$, this says the success probability is $p$ and the conditional law is $\mu$;
when $p=0$, no conditional law on the null success event is needed.

With $k$ independent draws from `a`, return the first successful output, or `d` if all fail
(including $k=0$). Then the total variation distance to $\mu$ is at most $(1-p)^k$.
In particular, if $p=1/m$ for a positive natural number $m$, $n m$ attempts give distance at most
$e^{-n}$ for every natural number $n$.

Source: the ATLAS roadmap page of the same title. For the motivating simulation, see Goldwasser,
Micali and Rackoff, *The Knowledge Complexity of Interactive Proof Systems*, Section 5,
proof of Theorem 1. -/
theorem totalVariationDist_firstSuccessLaw_le (a : Measure (Unit ⊕ Ω)) [IsProbabilityMeasure a]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (hp : p ∈ I) (d : Ω)
    (h : a.comap Sum.inr = ENNReal.ofReal p • μ) :
    (∀ k : ℕ, totalVariationDist (firstSuccessLaw a d k) μ ≤ (1 - p) ^ k) ∧
    (∀ m n : ℕ, 0 < m → p = 1 / (m : ℝ) →
      totalVariationDist (firstSuccessLaw a d (n * m)) μ ≤ Real.exp (-(n : ℝ))) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have bound (k : ℕ) : totalVariationDist (firstSuccessLaw a d k) μ ≤ (1 - p) ^ k := by
    let r : I := ⟨(1 - p) ^ k, pow_nonneg hq _, pow_le_one₀ hq (sub_le_self _ hp.1)⟩
    have hmix : firstSuccessLaw a d k =
        unitInterval.toNNReal (σ r) • μ + unitInterval.toNNReal r • Measure.dirac d := by
      simpa only [ENNReal.smul_def, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
        unitInterval.coe_symm_eq] using firstSuccessLaw_eq_mixture a μ p hp d h k
    calc totalVariationDist (firstSuccessLaw a d k) μ
        = (r : ℝ) * totalVariationDist (Measure.dirac d) μ := by
          simp only [hmix, totalVariationDist_mixture_left]
      _ ≤ (1 - p) ^ k := mul_le_of_le_one_right r.2.1 totalVariationDist_le_one
  refine ⟨bound, fun m n hm hp_eq => (bound (n * m)).trans ?_⟩
  calc (1 - p) ^ (n * m) ≤ Real.exp (-p) ^ (n * m) :=
        pow_le_pow_left₀ hq (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_nat_mul, Nat.cast_mul, hp_eq]
      congr 1
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp

end MathlibExt.Probability.TotalVariationDistance
