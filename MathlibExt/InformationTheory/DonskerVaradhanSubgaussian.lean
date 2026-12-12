/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
import MathlibExt.InformationTheory.DonskerVaradhan
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic

/-!
# Expectations under a change of measure of finite relative entropy

Let $\mu$ and $\nu$ be probability measures on a common measurable space with
$D_{\mathrm{KL}}(\mu\|\nu)<\infty$, and let $f$ be a measurable real-valued function on that space.
For $g$ integrable under $\mu$ with $e^g$ integrable under $\nu$, the Donsker–Varadhan inequality
`∫ g dμ - log ∫ exp g dν ≤ KL(μ ‖ ν)` compares the expectations of a function under the two measures
through its exponential moments under `ν`.

## Main results

* `integrable_of_integrable_exp_abs`: if `exp |f|` is `ν`-integrable, then `f` is `μ`-integrable and
  `∫ |f| dμ ≤ KL(μ ‖ ν) + log ∫ exp |f| dν`.
* `abs_integral_sub_integral_le_sqrt`: if `f - ∫ f dν` is sub-Gaussian under `ν` with variance
  proxy `c`, then `f` is `μ`-integrable and `|∫ f dμ - ∫ f dν| ≤ √(2 c KL(μ ‖ ν))`.

## Implementation notes

The Donsker–Varadhan inequality for bounded functions, applied to the truncations `min(|f|, n)`,
bounds their `μ`-integrals uniformly in `n`, and monotone convergence gives the integrability of
`f`. With `f` integrable, the inequality for integrable functions, applied to `t (f - ∫ f dν)`
for every real `t`, gives `t (∫ f dμ - ∫ f dν) ≤ KL(μ ‖ ν) + c t² / 2`; a quadratic in `t` that
stays nonnegative has a nonpositive discriminant, which is the bound.

## References

* A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning
  algorithms*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Lemma 1
  (p. 3); its proof is Appendix A (p. 11) of arXiv:1705.07809v2, the version read, whose
  numbering the proceedings share. The proof there is written for the joint law of a pair of
  random variables and the product of its marginals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

namespace MathlibExt.InformationTheory.DonskerVaradhanSubgaussian

open MathlibExt.InformationTheory.DonskerVaradhan

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} {f : α → ℝ}

/-- `ofReal |a| = ⨆ n, ofReal (min |a| n)`. -/
private lemma ofReal_abs_eq_iSup (a : ℝ) :
    ENNReal.ofReal |a| = ⨆ n : ℕ, ENNReal.ofReal (min |a| n) := by
  refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨n, hn⟩ := exists_nat_ge |a|
  calc ENNReal.ofReal |a| = ENNReal.ofReal (min |a| n) := by rw [min_eq_left hn]
    _ ≤ ⨆ n : ℕ, ENNReal.ofReal (min |a| n) := le_iSup (fun n : ℕ => ENNReal.ofReal (min |a| n)) n

/-- **Exponential moments give integrability under a measure of finite relative entropy.** Let
`μ` and `ν` be probability measures on `α` with `KL(μ ‖ ν) < ∞`, and let `f : α → ℝ` be
measurable with `∫ exp |f| dν < ∞`. Then `f` is `μ`-integrable and
`∫ |f| dμ ≤ KL(μ ‖ ν) + log ∫ exp |f| dν`.

Source: derived here, from the Donsker–Varadhan inequality for the bounded functions
`min(|f|, n)`, `n ∈ ℕ`, and monotone convergence. -/
theorem integrable_of_integrable_exp_abs [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKL : klDiv μ ν ≠ ⊤) (hf : Measurable f) (hexp : Integrable (fun x => exp |f x|) ν) :
    Integrable f μ ∧ ∫ x, |f x| ∂μ ≤ (klDiv μ ν).toReal + log (∫ x, exp |f x| ∂ν) := by
  set B := (klDiv μ ν).toReal + log (∫ x, exp |f x| ∂ν) with hB
  have hm : ∀ n : ℕ, Measurable fun x => min |f x| (n : ℝ) := fun n =>
    hf.abs.min measurable_const
  have hb : ∀ (n : ℕ) (x : α), |min |f x| (n : ℝ)| ≤ n := fun n x => by
    rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  -- The truncations have `μ`-integrals at most `B`.
  have htrunc : ∀ n : ℕ, ∫ x, min |f x| (n : ℝ) ∂μ ≤ B := by
    intro n
    have hDV := integral_sub_log_integral_exp_le_toReal_klDiv hKL (hm n) (hb n)
    have hint := (integrable_of_bounded (μ := ν) (hm n) (hb n)).2
    have hle : ∫ x, exp (min |f x| (n : ℝ)) ∂ν ≤ ∫ x, exp |f x| ∂ν :=
      integral_mono hint hexp fun x => exp_le_exp.2 (min_le_left _ _)
    have hlog := log_le_log (integral_exp_pos hint) hle
    linarith
  -- Monotone convergence.
  have hlint : ∫⁻ x, ENNReal.ofReal |f x| ∂μ ≤ ENNReal.ofReal B := by
    simp_rw [ofReal_abs_eq_iSup]
    rw [lintegral_iSup (fun n => (hm n).ennreal_ofReal)
      (fun n k hnk x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hnk)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_bounded (hm n) (hb n)).1
      (Filter.Eventually.of_forall fun x => le_min (abs_nonneg _) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (htrunc n)
  have hfin : HasFiniteIntegral f μ := by
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hfμ : Integrable f μ := ⟨hf.aestronglyMeasurable, hfin⟩
  refine ⟨hfμ, ?_⟩
  have hB0 : 0 ≤ B := by
    have h1 : 1 ≤ ∫ x, exp |f x| ∂ν := by
      calc (1 : ℝ) = ∫ _x, (1 : ℝ) ∂ν := by simp
        _ ≤ ∫ x, exp |f x| ∂ν :=
          integral_mono (integrable_const 1) hexp fun x => one_le_exp (abs_nonneg _)
    have := log_nonneg h1
    have := ENNReal.toReal_nonneg (a := klDiv μ ν)
    linarith
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => abs_nonneg _)
    hf.abs.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hlint

/-- A real `a` with `t a ≤ K + s t² / 2` for every real `t`, where `s ≥ 0`, has
`|a| ≤ √(2 s K)`. -/
private lemma abs_le_sqrt_of_forall_mul_le {a K s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, t * a ≤ K + s * t ^ 2 / 2) : |a| ≤ √(2 * s * K) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rcases hs.eq_or_lt with rfl | hs
  · -- With `s = 0`, `t a ≤ K` for every `t` forces `a = 0`.
    by_contra hne
    have ha : a ≠ 0 := by
      rintro rfl
      simp at hne
    have hK := h ((|K| + 1) / a)
    rw [div_mul_cancel₀ _ ha] at hK
    have := le_abs_self K
    linarith
  · have hst := h (a / s)
    have hsne : s ≠ 0 := hs.ne'
    have : a ^ 2 / s ≤ K + a ^ 2 / (2 * s) := by
      convert hst using 1
      · field_simp
      · field_simp
    have h2 : a ^ 2 / (2 * s) ≤ K := by
      have : a ^ 2 / s = 2 * (a ^ 2 / (2 * s)) := by field_simp
      linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith

/-- **Expectations under a change of measure of finite relative entropy.** Let `μ` and `ν` be
probability measures on `α` with `KL(μ ‖ ν) < ∞`, and let `f : α → ℝ` be measurable and
sub-Gaussian under `ν` with variance proxy `c ≥ 0`: for every real `t`, the moment generating
function `∫ exp(t (f - ∫ f dν)) dν` is finite and at most `exp(c t² / 2)`. Then `f` is
`μ`-integrable and
`|∫ f dμ - ∫ f dν| ≤ √(2 c KL(μ ‖ ν))`,
the relative entropy taken in nats.

Source: A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of
learning algorithms*, NeurIPS 30 (2017), the proof of Lemma 1 in Appendix A (p. 11) of
arXiv:1705.07809v2, the version read, which is written there for the joint law of a pair of random
variables and the product of its marginals. Derived here: the statement for two arbitrary
probability measures, and the integrability of `f` under `μ`. -/
theorem abs_integral_sub_integral_le_sqrt [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKL : klDiv μ ν ≠ ⊤) (hf : Measurable f) {c : ℝ≥0}
    (hsub : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂ν) c ν) :
    Integrable f μ ∧ |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √(2 * c * (klDiv μ ν).toReal) := by
  set m := ∫ y, f y ∂ν with hm
  have hg : Measurable fun x => f x - m := hf.sub_const m
  have hexp_abs : Integrable (fun x => exp |f x - m|) ν := by
    refine ((hsub.integrable_exp_mul 1).add (hsub.integrable_exp_mul (-1))).mono'
      hg.abs.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, neg_mul, one_mul]
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    rcases le_total 0 (f x - m) with h | h
    · rw [abs_of_nonneg h]
      linarith [exp_pos (-(f x - m))]
    · rw [abs_of_nonpos h]
      linarith [exp_pos (f x - m)]
  have hgμ : Integrable (fun x => f x - m) μ :=
    (integrable_of_integrable_exp_abs hKL hg hexp_abs).1
  have hfμ : Integrable f μ := by
    refine (hgμ.add (integrable_const m)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  refine ⟨hfμ, ?_⟩
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hKL
  have hK : (klDiv μ ν).toReal = ∫ x, llr μ ν x ∂μ := toReal_klDiv_of_measure_eq hac (by simp)
  refine abs_le_sqrt_of_forall_mul_le (NNReal.coe_nonneg c) fun t => ?_
  have hDV := integral_sub_log_integral_exp_le_integral_llr hac hllr (hgμ.const_mul t)
    (hsub.integrable_exp_mul t)
  have hcgf := hsub.cgf_le t
  have hcgf_eq : cgf (fun x => f x - m) ν t = log (∫ x, exp (t * (f x - m)) ∂ν) := rfl
  have hint : ∫ x, t * (f x - m) ∂μ = t * (∫ x, f x ∂μ - m) := by
    rw [integral_const_mul, integral_sub hfμ (integrable_const m)]
    simp
  rw [hcgf_eq] at hcgf
  rw [hint, ← hK] at hDV
  linarith

end MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
