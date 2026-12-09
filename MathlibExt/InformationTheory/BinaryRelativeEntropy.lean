/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.MeanInequalities
import MathlibExt.InformationTheory.DonskerVaradhanFormula
import MathlibExt.InformationTheory.InformationMeasures

/-!
# Binary relative entropy in nats

Binary relative entropy is the measure KL divergence between Bernoulli laws, including the
extended value at a support mismatch. Holding the reference law fixed gives a convex function
of the success probability, even at the endpoints. Its exponential at every nonnegative scale
is convex as well, with value one everywhere at scale zero.

Source: Cover and Thomas, *Elements of Information Theory*, 2nd ed. (2006), §2.3,
(2.26) and Example 2.3.1 (2.31); Theorems 2.6.3 and 2.7.2. Using the natural logarithm
instead of the book's base two multiplies the divergence by `log 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace MathlibExt.InformationTheory

/-- Binary relative entropy in nats, `KL(Ber(q) ‖ Ber(p))`, for two success probabilities in
`[0,1]`. The extended value retains a positive first-law mass over zero reference mass. -/
noncomputable def binaryRelativeEntropy (q p : unitInterval) : ℝ≥0∞ :=
  _root_.InformationTheory.klDiv (bernoulliMeasure true false q) (bernoulliMeasure true false p)

private noncomputable abbrev law (r : unitInterval) := (bernoulliMeasure true false r).toPMF

private lemma mass_true (r : unitInterval) : law r true = (unitInterval.toNNReal r : ℝ≥0∞) := by
  simp [law, Measure.toPMF_apply]

private lemma mass_false (r : unitInterval) : law r false =
    (unitInterval.toNNReal (unitInterval.symm r) : ℝ≥0∞) := by
  simp [law, Measure.toPMF_apply]

private lemma weight_eq_zero {r : unitInterval} : (unitInterval.toNNReal r : ℝ≥0∞) = 0 ↔ r = 0 := by
  rw [ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal]
  exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩

/-- Binary relative entropy is infinite precisely when the reference parameter is an endpoint
and the first law assigns positive probability to the reference law's missing atom. -/
theorem binaryRelativeEntropy_eq_top_iff (q p : unitInterval) :
    binaryRelativeEntropy q p = ∞ ↔ (p = 0 ∧ q ≠ 0) ∨ (p = 1 ∧ q ≠ 1) := by
  change _root_.InformationTheory.klDiv _ _ = ∞ ↔ _
  rw [← Measure.toPMF_toMeasure (bernoulliMeasure true false q),
    ← Measure.toPMF_toMeasure (bernoulliMeasure true false p),
    _root_.InformationTheory.klDiv_toMeasure_eq_top_iff]
  change (∃ b : Bool, law p b = 0 ∧ law q b ≠ 0) ↔ _
  simp only [Bool.exists_bool, mass_false, mass_true, ne_eq, weight_eq_zero,
    unitInterval.symm_eq_zero]
  tauto

/-- Where the binary relative entropy is finite, that is, when $p = 0 \to q = 0$ and
$p = 1 \to q = 1$, it is the two-term formula in nats: `ENNReal.ofReal` of
$q \log(q/p) + (1 - q) \log((1 - q)/(1 - p))$. The `ofReal` applies to the whole sum, not its
summands, which can be negative. A term with a zero numerator is $0$: the first term when $q = 0$
and the second when $q = 1$, including at the matching endpoints. -/
theorem binaryRelativeEntropy_eq_ofReal (q p : unitInterval)
    (h0 : p = 0 → q = 0) (h1 : p = 1 → q = 1) : binaryRelativeEntropy q p =
      ENNReal.ofReal ((q : ℝ) * Real.log (q / (p : ℝ)) +
        (1 - (q : ℝ)) * Real.log ((1 - (q : ℝ)) / (1 - (p : ℝ)))) := by
  have hs : ∀ b, law p b = 0 → law q b = 0 := by
    intro b
    cases b <;> simp only [mass_true, mass_false, weight_eq_zero, unitInterval.symm_eq_zero]
    · exact h1
    · exact h0
  have h := _root_.InformationTheory.klDiv_toMeasure_eq_ofReal_sum hs
  have ht (r : unitInterval) : (bernoulliMeasure true false r).real {true} = r := by simp
  have hf (r : unitInterval) : (bernoulliMeasure true false r).real {false} = 1 - (r : ℝ) := by simp
  simpa only [binaryRelativeEntropy, law, Measure.toPMF_toMeasure, Fintype.sum_bool,
    Measure.toPMF_apply, ← Measure.real_def, ht, hf] using h

/-- Binary relative entropy vanishes exactly when the two success probabilities are equal. -/
theorem binaryRelativeEntropy_eq_zero_iff (q p : unitInterval) :
    binaryRelativeEntropy q p = 0 ↔ q = p := by
  rw [binaryRelativeEntropy, _root_.InformationTheory.klDiv_eq_zero_iff]
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ rfl⟩
  simpa using congrArg (fun μ : Measure Bool => μ.real {true}) h

/-- Mixing the first Bernoulli parameter cannot increase relative entropy above the same
mixture of the two divergences. This holds on the entire closed interval for both parameters,
with extended nonnegative values and `0 * ∞ = 0` for a law assigned weight zero. -/
theorem binaryRelativeEntropy_convexComb_le (x y p t : unitInterval) :
    binaryRelativeEntropy (Icc.convexComb x y t) p ≤
      (unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) * binaryRelativeEntropy x p +
      (unitInterval.toNNReal t : ℝ≥0∞) * binaryRelativeEntropy y p := by
  unfold binaryRelativeEntropy
  conv_lhs => rw [DonskerVaradhan.klDiv_eq_iSup]
  refine iSup₂_le fun f ⟨hf, C, hC⟩ => ?_
  let gain (r : unitInterval) := (∫ z, f z ∂bernoulliMeasure true false r) -
    Real.log (∫ z, Real.exp (f z) ∂bernoulliMeasure true false p)
  change ENNReal.ofReal (gain (Icc.convexComb x y t)) ≤ _
  have hmix : gain (Icc.convexComb x y t) = (1 - (t : ℝ)) * gain x + t * gain y := by
    simp only [gain, integral_bernoulliMeasure, Icc.coe_convexComb, smul_eq_mul]
    ring
  rw [hmix]
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr t.2.2), ENNReal.ofReal_mul t.2.1]
  have bound (r : unitInterval) : ENNReal.ofReal (gain r) ≤
      _root_.InformationTheory.klDiv (bernoulliMeasure true false r)
        (bernoulliMeasure true false p) :=
    DonskerVaradhan.ofReal_integral_sub_log_integral_exp_le_klDiv hf hC
  have weight (r : unitInterval) : ENNReal.ofReal (r : ℝ) = ↑(unitInterval.toNNReal r) := by
    rw [← unitInterval.coe_toNNReal r, ENNReal.ofReal_coe_nnreal]
  rw [← unitInterval.coe_symm_eq t, weight, weight]
  exact add_le_add (mul_le_mul_right (bound x) _) (mul_le_mul_right (bound y) _)

private lemma exp_weighted (w : ℝ≥0) (d : ℝ≥0∞) :
    EReal.exp ((↑((w : ℝ≥0∞) * d) : EReal)) = EReal.exp (d : EReal) ^ (w : ℝ) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_nnreal_eq_coe_real, mul_comm, EReal.exp_mul]

/-- The exponential of any nonnegative multiple of binary relative entropy is convex in the
first success probability. Using the extended exponential retains infinity for positive scale;
at scale zero the function is identically one, including where the divergence is infinite. -/
theorem exp_binaryRelativeEntropy_convexComb_le (x y p t : unitInterval) (s : ℝ≥0) :
    EReal.exp (↑((s : ℝ≥0∞) * binaryRelativeEntropy (Icc.convexComb x y t) p) : EReal) ≤
      (unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) *
        EReal.exp (↑((s : ℝ≥0∞) * binaryRelativeEntropy x p) : EReal) +
      (unitInterval.toNNReal t : ℝ≥0∞) *
        EReal.exp (↑((s : ℝ≥0∞) * binaryRelativeEntropy y p) : EReal) := by
  let a := unitInterval.toNNReal (unitInterval.symm t)
  let b := unitInterval.toNNReal t
  let d := (s : ℝ≥0∞) * binaryRelativeEntropy x p
  let e := (s : ℝ≥0∞) * binaryRelativeEntropy y p
  have h : (s : ℝ≥0∞) * binaryRelativeEntropy (Icc.convexComb x y t) p ≤ a * d + b * e := by
    calc
      _ ≤ (s : ℝ≥0∞) * ((a : ℝ≥0∞) * binaryRelativeEntropy x p +
          (b : ℝ≥0∞) * binaryRelativeEntropy y p) :=
        mul_le_mul_right (binaryRelativeEntropy_convexComb_le x y p t) _
      _ = _ := by dsimp only [d, e]; rw [mul_add]; ac_rfl
  refine (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)).trans ?_
  rw [EReal.coe_ennreal_add, EReal.exp_add, exp_weighted a d, exp_weighted b e]
  exact ENNReal.geom_mean_le_arith_mean2_weighted a b _ _
    (unitInterval.toNNReal_symm_add_toNNReal t)

end MathlibExt.InformationTheory
