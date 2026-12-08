/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

namespace WantedExt.Biology.QuotientCombinerWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped ENNReal

/-- The quotient `min (p / e) 1`, with extended nonnegative division: `0 / 0 = 0`,
positive `p / 0 = ∞`, and `p / ∞ = 0`. Clipping precedes conversion to a real value. -/
noncomputable def quotientCombiner (p : unitInterval) (e : ℝ≥0∞) : unitInterval :=
  ⟨(min (ENNReal.ofReal (p : ℝ) / e) 1).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)⟩

/-- **Quotient combiner of an independent p-value and e-value.** For a null hypothesis $H$, a
p-value is a random variable $P$ with values in $[0, 1]$ that is valid under $H$,
$\Pr(P \le t) \le t$ for all $t \in [0, 1]$, and an e-value is a random variable $E$ with values in
$[0, \infty]$ and $\mathbb{E}[E] \le 1$ under $H$. Define the quotient combiner
$Q : [0, 1] \times [0, \infty] \to [0, 1]$,

$$Q(p, e) = \frac{p}{e} \wedge 1$$

(with $0/0 = 0$, $p/0 = \infty$ for $p > 0$ and $p/\infty = 0$, so $Q(0, 0) = 0$; setting
$Q(0, 0) = 1$ would make $Q$ inadmissible since replacing $Q(0, 0)$ by $0$ preserves validity
because $\Pr(P = 0) = 0$ for every valid p-value $P$). **Theorem.** If $P$ and $E$ are independent
under $H$, then $Q(P, E)$ is a valid p-value, and $Q$ is admissible in the source's class: no
function $F : [0, 1] \times [0, \infty] \to [0, 1]$ that is nondecreasing in $p$, nonincreasing in
$e$, and returns a valid p-value $F(P, E)$ for every independent valid p-value $P$ and e-value $E$
satisfies $F \le Q$ pointwise with $F(p, e) < Q(p, e)$ for some $(p, e)$.

Source: N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple
testing*, Biometrika (2023). <https://doi.org/10.1093/biomet/asad057> Section 3.1, Theorem 3.1 and
Remark 3.2; proof in the supplement, Section S1.1(ii). Section numbering follows the authors'
manuscript; the journal's numbering may differ. -/
public theorem_wanted quotientCombiner_valid_and_admissible :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
      (hPm : Measurable P) (hEm : Measurable E)
      (hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
      (hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (hPE : IndepFun P E μ),
      IsValidPValue μ (fun ω => (quotientCombiner (P ω) (E ω) : ℝ))) ∧
    (∀ (F : unitInterval → ℝ≥0∞ → unitInterval)
      (hFp : ∀ e, Monotone (fun p => F p e))
      (hFe : ∀ p, Antitone (F p))
      (hFvalid : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
        (hPm : Measurable P) (hEm : Measurable E)
        (hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
        (hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (hPE : IndepFun P E μ),
        IsValidPValue μ (fun ω => (F (P ω) (E ω) : ℝ)))
      (hFle : ∀ p e, F p e ≤ quotientCombiner p e),
      ¬ ∃ p e, F p e < quotientCombiner p e)

end WantedExt.Biology.QuotientCombinerWanted
