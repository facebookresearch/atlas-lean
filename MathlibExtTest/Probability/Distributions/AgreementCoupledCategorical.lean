/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.AgreementCoupledCategorical

/-!
# Tests for agreement-coupled categorical distributions

Concrete checks of `agreementFactor`, `agreementWeight`, `agreementNormalizer`, `agreementProb`,
`categoricalMeasure` and `agreementLaw`, computed by unfolding the definitions:

* three coordinates with couplings `φ k l` that differ for `k < l`, `k = l` and `k > l`, so
  that only the entries with `k < l` may enter, and weight vectors that differ between
  coordinates;
* two coordinates with weight vectors `π 0 = (1/4, 3/4)`, `π 1 = (1/3, 2/3)` and coupling
  `φ 0 1 = 2` (with `φ 1 0 = 100` and diagonal `7`), where the normalizer is `13/6`, the
  agreeing labelling `(1, 1)` has probability `9/13`, the disagreeing labelling `(0, 1)` has
  probability `1/13` and the event `c 0 = c 1` has probability `21/26`;
* categorical measures of a probability vector and of a vector with a negative entry.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Probability.Distributions.AgreementCoupledCategorical

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- **Test couplings on three coordinates.** The matrix with $\varphi_{01} = 1$,
$\varphi_{02} = 2$, $\varphi_{12} = 3$, diagonal entries $5$, and $\varphi_{10} = 10$,
$\varphi_{20} = 20$, $\varphi_{21} = 30$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def φ3 : Fin 3 → Fin 3 → ℝ := ![![5, 1, 2], ![10, 5, 3], ![20, 30, 5]]

/-- **Test weights on three coordinates.** The weight vectors $(1/4, 3/4)$, $(1/3, 2/3)$ and
$(1/2, 1/2)$ on two labels.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def π3 : Fin 3 → Fin 2 → ℝ := ![![1 / 4, 3 / 4], ![1 / 3, 2 / 3], ![1 / 2, 1 / 2]]

/-- **Test weights on two coordinates.** The weight vectors $(1/4, 3/4)$ and $(1/3, 2/3)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def π2 : Fin 2 → Fin 2 → ℝ := ![![1 / 4, 3 / 4], ![1 / 3, 2 / 3]]

/-- **Test couplings on two coordinates.** The matrix with $\varphi_{01} = 2$,
$\varphi_{10} = 100$ and diagonal entries $7$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def φ2 : Fin 2 → Fin 2 → ℝ := ![![7, 2], ![100, 7]]

/-- **Sums over labellings of two coordinates.** A sum over $c : \{0, 1\} \to \alpha$ is the
double sum over $(c_0, c_1)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem sum_fin_two_fun {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 2 → α) → M) :
    ∑ c, f c = ∑ a, ∑ b, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg f ?_
  funext i
  fin_cases i <;> rfl

/-! ### Agreement factors and weights -/

/-- **Test: only the pair `(0, 1)` agrees.** For $c = (0, 0, 1)$ the agreement factor is
$1 + \varphi_{01} = 2$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementFactor_φ3_001 : agreementFactor φ3 ![(0 : Fin 2), 0, 1] = 2 := by
  simp +decide [agreementFactor, prod_filter, Fin.prod_univ_three, φ3]
  norm_num

/-- **Test: only the pair `(0, 2)` agrees.** For $c = (1, 0, 1)$ the agreement factor is
$1 + \varphi_{02} = 3$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementFactor_φ3_101 : agreementFactor φ3 ![(1 : Fin 2), 0, 1] = 3 := by
  simp +decide [agreementFactor, prod_filter, Fin.prod_univ_three, φ3]
  norm_num

/-- **Test: all pairs agree.** For $c = (1, 1, 1)$ the agreement factor is
$(1 + 1)(1 + 2)(1 + 3) = 24$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementFactor_φ3_111 : agreementFactor φ3 ![(1 : Fin 2), 1, 1] = 24 := by
  simp +decide [agreementFactor, prod_filter, Fin.prod_univ_three, φ3]
  norm_num

/-- **Test: the agreement factor ignores the disagreeing pairs.** For $c = (0, 0, 1)$ the
agreement factor is not $3$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementFactor_φ3_001_ne : agreementFactor φ3 ![(0 : Fin 2), 0, 1] ≠ 3 := by
  rw [agreementFactor_φ3_001]
  norm_num

/-- **Test: an agreement-coupled weight on three coordinates.** For $c = (0, 0, 1)$ the weight is
$\frac14 \cdot \frac13 \cdot \frac12 \cdot 2 = \frac1{12}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementWeight_π3_φ3_001 : agreementWeight π3 φ3 ![(0 : Fin 2), 0, 1] = 1 / 12 := by
  simp +decide [agreementWeight, agreementFactor, prod_filter, Fin.prod_univ_three, π3, φ3]
  norm_num

/-! ### Two coordinates -/

/-- **Test: normalizer for two coordinates.** For the two-coordinate test data the normalizing
constant is $\frac14 + \frac16 + \frac14 + \frac32 = \frac{13}6$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementNormalizer_π2_φ2 : agreementNormalizer π2 φ2 = 13 / 6 := by
  rw [agreementNormalizer, sum_fin_two_fun]
  simp +decide [agreementWeight, agreementFactor, prod_filter, Fin.prod_univ_two,
    Fin.sum_univ_two, π2, φ2]
  norm_num

/-- **Test: the normalizer uses the coupling of the ordered pair.** For the two-coordinate test
data the normalizing constant is not $1 + 100 \cdot \frac7{12}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementNormalizer_π2_φ2_ne : agreementNormalizer π2 φ2 ≠ 1 + 100 * (7 / 12) := by
  rw [agreementNormalizer_π2_φ2]
  norm_num

/-- **Test: probability of an agreeing labelling.** For the two-coordinate test data the
labelling $(1, 1)$ has probability $\frac34 \cdot \frac23 \cdot 3 / \frac{13}6 = \frac9{13}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementProb_π2_φ2_11 : agreementProb π2 φ2 ![1, 1] = 9 / 13 := by
  rw [agreementProb, agreementNormalizer_π2_φ2]
  simp +decide [agreementWeight, agreementFactor, prod_filter, Fin.prod_univ_two, π2, φ2]
  norm_num

/-- **Test: probability of a disagreeing labelling.** For the two-coordinate test data the
labelling $(0, 1)$ has probability $\frac14 \cdot \frac23 / \frac{13}6 = \frac1{13}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementProb_π2_φ2_01 : agreementProb π2 φ2 ![0, 1] = 1 / 13 := by
  rw [agreementProb, agreementNormalizer_π2_φ2]
  simp +decide [agreementWeight, agreementFactor, prod_filter, Fin.prod_univ_two, π2, φ2]
  norm_num

/-- **Test: the agreeing labelling is up-weighted.** For the two-coordinate test data the
probability of $(1, 1)$ differs from its probability $\frac34 \cdot \frac23$ under independence.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementProb_π2_φ2_11_ne : agreementProb π2 φ2 ![1, 1] ≠ 3 / 4 * (2 / 3) := by
  rw [agreementProb_π2_φ2_11]
  norm_num

/-! ### Laws -/

/-- **Test: the agreement-coupled law at a labelling.** For the two-coordinate test data the law
gives $\{(1, 1)\}$ mass $\frac9{13}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementLaw_π2_φ2_11 :
    agreementLaw π2 φ2 {![1, 1]} = ENNReal.ofReal (9 / 13) := by
  rw [← agreementProb_π2_φ2_11]
  simp [agreementLaw, Set.indicator_apply]

/-- **Test: probability of agreement for two coordinates.** For the two-coordinate test data the
event $c_0 = c_1$ has probability $\frac3{26} + \frac9{13} = \frac{21}{26}$, computed from the
definition of the law.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementLaw_π2_φ2_agree :
    agreementLaw π2 φ2 {c | c 0 = c 1} = ENNReal.ofReal (21 / 26) := by
  have h00 : agreementProb π2 φ2 ![0, 0] = 3 / 26 := by
    rw [agreementProb, agreementNormalizer_π2_φ2]
    simp +decide [agreementWeight, agreementFactor, prod_filter, Fin.prod_univ_two, π2, φ2]
    norm_num
  have hsum : agreementLaw π2 φ2 {c | c 0 = c 1} =
      ENNReal.ofReal (agreementProb π2 φ2 ![0, 0]) +
        ENNReal.ofReal (agreementProb π2 φ2 ![1, 1]) := by
    simp only [agreementLaw, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [sum_fin_two_fun]
    simp [Measure.dirac_apply, Set.indicator_apply, Fin.sum_univ_two]
  rw [hsum, h00, agreementProb_π2_φ2_11, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Test: the closed form matches the direct computation.** For the two-coordinate test data
the formula $(1 + \varphi_{01}) s / (1 + \varphi_{01} s)$ with $s = \frac7{12}$ gives
$\frac{21}{26}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementLaw_agree_fin_two_π2_φ2 :
    ENNReal.ofReal ((1 + φ2 0 1) * (∑ a, π2 0 a * π2 1 a) /
      (1 + φ2 0 1 * ∑ a, π2 0 a * π2 1 a)) = ENNReal.ofReal (21 / 26) := by
  congr 1
  simp [Fin.sum_univ_two, π2, φ2]
  norm_num

/-- **Test: a categorical measure at a label.** The categorical measure of $(1/4, 3/4)$ gives
$\{1\}$ mass $3/4$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem categoricalMeasure_test_one :
    categoricalMeasure ![(1 : ℝ) / 4, 3 / 4] {1} = ENNReal.ofReal (3 / 4) := by
  simp [categoricalMeasure]

/-- **Test: a categorical measure has total mass one.** The categorical measure of
$(1/4, 3/4)$ has total mass $1$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem categoricalMeasure_test_univ :
    categoricalMeasure ![(1 : ℝ) / 4, 3 / 4] Set.univ = 1 := by
  simp only [categoricalMeasure, Fin.sum_univ_two, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Test: negative weights are read as zero.** The categorical measure of $(-1, 2)$ gives
$\{0\}$ mass $0$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem categoricalMeasure_test_neg :
    categoricalMeasure ![(-1 : ℝ), 2] {0} = 0 := by
  simp [categoricalMeasure]

end MathlibExtTest.Probability.Distributions.AgreementCoupledCategorical
