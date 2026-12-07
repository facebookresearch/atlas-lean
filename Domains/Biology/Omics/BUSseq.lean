/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.Binomial

/-!
# Negative-binomial mixture model with expression-dependent dropout (BUSseq)

BUSseq models single-cell RNA-sequencing counts of genes `g = 1, …, G` in cells `i = 1, …, n_b` of
batches `b = 1, …, B`. A cell of batch `b` has an unobserved cell type `W_{bi} = k` with
probability `π_{bk}`. Given `W_{bi} = k`, the true count `X_{big}` of gene `g` is negative binomial
with mean `μ_{big} = exp(α_g + β_{gk} + ν_{bg} + δ_{bi})` and overdispersion `φ_{bg}`, with mass
`f_NB(x; μ, φ) = C(φ + x - 1, x) (μ / (μ + φ)) ^ x (φ / (μ + φ)) ^ φ`. Given `X_{big} = x`, a
dropout indicator `Z_{big}` is Bernoulli with probability `σ(γ_{b0} + γ_{b1} x)`, where
`σ(t) = e^t / (1 + e^t)`, and the observed count is `Y_{big} = X_{big} (1 - Z_{big})`. The
baseline constraints are `β_{g1} = 0`, `ν_{1g} = 0` and `δ_{b1} = 0`. Cells are independent, and
the genes of a cell are independent given its cell type.

Summing the latent count out gives the observed mass given the cell type,
`P(Y = 0 | k) = f_NB(0; μ, φ) + ∑_{x ≥ 1} σ(γ_{b0} + γ_{b1} x) f_NB(x; μ, φ)` and
`P(Y = y | k) = (1 - σ(γ_{b0} + γ_{b1} y)) f_NB(y; μ, φ)` for `y > 0`, and the observed-data
likelihood `L_o(Θ | y) = ∏_b ∏_i ∑_k π_{bk} ∏_g P(Y_{big} = y_{big} | k)`.

## Main definitions

* `dropoutProb γ₀ γ₁ x`: the logistic dropout probability `σ(γ₀ + γ₁ x)`.
* `latentMass`, `latentLaw`: the joint law of the true count and the dropout indicator.
* `observe`: the observation map `(x, z) ↦ x (1 - z)`.
* `entryLaw`: the law of one observed count given the cell type; `observedMass`: its mass formula.
* `Params`: the BUSseq parameters `Θ = (π, α, β, ν, δ, φ, γ)` with their constraints.
* `Params.mean`, `Params.cellLaw`, `Params.dataLaw`, `Params.likelihood`: the log-linear means,
  the cell-type mixture law of one cell, the law of the whole count array, and `L_o`.

## Main results

* `negBinomialReal_eq_choose`: the binomial-coefficient form of the negative binomial mass.
* `dropoutProb_eq`, `logit_dropoutProb`: the logistic dropout curve and its linear log-odds.
* `hasSum_latentMass_fiber`, `entryLaw_real_singleton`: the observed mass is the latent mass of the
  fiber of `Y = y`; normalization `hasSum_latentMass`, `hasSum_observedMass`; the degenerate mean
  `observedMass_mean_zero`.
* `negBinomialReal_zero_lt_observedMass_zero`, `exp_neg_lt_observedMass_zero`,
  `dropoutMass_div_observedMass_zero_mem_Ioo`: dropout inflates the zero mass.
* `hasSum_mul_observedMass`, `observedMean_lt`, `integral_entryLaw`, `variance_entryLaw`: moments.
* `entryLaw_eq_zinbMeasure`, `variance_entryLaw_of_gamma₁_eq_zero`,
  `integral_entryLaw_lt_variance_of_gamma₁_eq_zero`: with constant dropout the observed law is
  zero-inflated negative binomial, and it is overdispersed.
* `dropoutProb_strictAnti`, `dropoutProb_params_eq`: the dropout curve.
* `Params.logMean_sub_logMean`, `Params.effects_eq_of_mean_eq`: cell-type contrasts are the same in
  every batch, and the means determine the log-linear effects.
* `Params.cellLaw_real_singleton`, `Params.dataLaw_real_singleton`, `Params.likelihood_pos`: the
  cell-type mixture identity and the observed-data likelihood as the probability of the data.

## References

* F. Song, G. M. A. Chan and Y. Wei, *Flexible experimental designs for valid single-cell
  RNA-sequencing experiments allowing batch effects correction*, Nature Communications 11 (2020),
  3274, Methods, “BUSseq model”, and Eq. (1). https://doi.org/10.1038/s41467-020-16905-2,
  PMCID PMC7330047, https://pmc.ncbi.nlm.nih.gov/articles/PMC7330047/
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.BUSseq

open MeasureTheory ProbabilityTheory

/-! ### The negative binomial mass -/

/-- **Negative binomial mass in binomial-coefficient form.** For every real size `φ`, real mean `μ`
and count `x`, the negative binomial mass `negBinomialReal φ μ x` is

`f_NB(x; μ, φ) = C(φ + x - 1, x) · (μ / (μ + φ)) ^ x · (φ / (μ + φ)) ^ φ`,

where `C(r, x) = Ring.choose r x = r (r - 1) ⋯ (r - x + 1) / x!` is the generalized binomial
coefficient and `(φ / (μ + φ)) ^ φ` is a real power. On the parameter domain `φ > 0`, `μ ≥ 0` it is
the mass of the negative binomial law with mean `μ` and variance `μ + μ² / φ`
(`ProbabilityTheory.hasSum_negBinomialReal`, `ProbabilityTheory.hasSum_mul_negBinomialReal`,
`ProbabilityTheory.variance_negBinomial`).

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, the mass function `f_NB` after Eq. (1),
https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem negBinomialReal_eq_choose (φ μ : ℝ) (x : ℕ) :
    negBinomialReal φ μ x =
      Ring.choose (φ + x - 1) x * (μ / (μ + φ)) ^ x * (φ / (μ + φ)) ^ φ := by
  have hx : (x.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero x)
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer φ x
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, Ring.multichoose_eq] at h
  have hc : Ring.choose (φ + x - 1) x = (ascPochhammer ℝ x).eval φ / x.factorial := by
    rw [← h]
    field_simp
  rw [negBinomialReal, hc, add_comm μ φ]
  ring

/-! ### The dropout curve -/

/-- **Logistic dropout probability.** In the source's model, a true count `x` of a gene in a cell
of a batch drops out, that is, is recorded as zero, with probability `p(x) = σ(γ₀ + γ₁ x)`: the
logistic function `σ(t) = 1 / (1 + e^{-t})` (`Real.sigmoid`) of a linear function of `x` with a
batch-specific intercept `γ₀` and log-odds ratio `γ₁`. Every real `γ₀` and `γ₁` is allowed, and
the count `x` is a natural number, cast to `ℝ`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def dropoutProb (γ₀ γ₁ : ℝ) (x : ℕ) : ℝ := Real.sigmoid (γ₀ + γ₁ * x)

/-- **Dropout probability in exponential form.** For all real `γ₀`, `γ₁` and every count `x`,
`σ(γ₀ + γ₁ x) = e^{γ₀ + γ₁ x} / (1 + e^{γ₀ + γ₁ x})`. -/
theorem dropoutProb_eq (γ₀ γ₁ : ℝ) (x : ℕ) :
    dropoutProb γ₀ γ₁ x = Real.exp (γ₀ + γ₁ * x) / (1 + Real.exp (γ₀ + γ₁ * x)) := by
  have he := Real.exp_pos (γ₀ + γ₁ * x)
  rw [dropoutProb, Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- **Retention probability.** For all real `γ₀`, `γ₁` and every count `x`, the probability that the
count is not dropped is `1 - σ(γ₀ + γ₁ x) = 1 / (1 + e^{γ₀ + γ₁ x})`. -/
theorem one_sub_dropoutProb (γ₀ γ₁ : ℝ) (x : ℕ) :
    1 - dropoutProb γ₀ γ₁ x = 1 / (1 + Real.exp (γ₀ + γ₁ * x)) := by
  have he := Real.exp_pos (γ₀ + γ₁ * x)
  rw [dropoutProb_eq]
  field_simp
  ring

/-- **Dropout probability is positive.** For all real `γ₀`, `γ₁` and every count `x`,
`0 < σ(γ₀ + γ₁ x)`. -/
theorem dropoutProb_pos (γ₀ γ₁ : ℝ) (x : ℕ) : 0 < dropoutProb γ₀ γ₁ x := Real.sigmoid_pos _

/-- **Dropout probability is below one.** For all real `γ₀`, `γ₁` and every count `x`,
`σ(γ₀ + γ₁ x) < 1`. -/
theorem dropoutProb_lt_one (γ₀ γ₁ : ℝ) (x : ℕ) : dropoutProb γ₀ γ₁ x < 1 := Real.sigmoid_lt_one _

/-- **Logit of the dropout probability.** For all real `γ₀`, `γ₁` and every count `x`, the log-odds
of a dropout are linear in the count: `log (p(x) / (1 - p(x))) = γ₀ + γ₁ x` with
`p(x) = σ(γ₀ + γ₁ x)`. -/
theorem logit_dropoutProb (γ₀ γ₁ : ℝ) (x : ℕ) :
    Real.log (dropoutProb γ₀ γ₁ x / (1 - dropoutProb γ₀ γ₁ x)) = γ₀ + γ₁ * x := by
  have he := Real.exp_pos (γ₀ + γ₁ * x)
  have h : dropoutProb γ₀ γ₁ x / (1 - dropoutProb γ₀ γ₁ x) = Real.exp (γ₀ + γ₁ * x) := by
    rw [one_sub_dropoutProb, dropoutProb_eq]
    field_simp
  rw [h, Real.log_exp]

/-- **Highly expressed genes drop out less.** For a real intercept `γ₀` and a negative log-odds
ratio `γ₁ < 0`, the dropout probability `σ(γ₀ + γ₁ x)` is strictly decreasing in the true count
`x`. The sign condition `γ₁ < 0` is condition (I) of the source's identifiability theorems.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods,
“Experimental designs”, Theorem 1, condition (I),
https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem dropoutProb_strictAnti (γ₀ : ℝ) {γ₁ : ℝ} (hγ₁ : γ₁ < 0) :
    StrictAnti (dropoutProb γ₀ γ₁) := by
  intro a b hab
  have h : (a : ℝ) < b := Nat.cast_lt.2 hab
  exact Real.sigmoid_lt (by nlinarith)

/-- **The dropout curve determines its parameters.** For real `γ₀`, `γ₁`, `γ₀'` and `γ₁'`, two
logistic dropout curves `σ(γ₀ + γ₁ x)` and `σ(γ₀' + γ₁' x)` that agree at the counts `x = 0` and
`x = 1` have the same intercept and the same log-odds ratio. -/
theorem dropoutProb_params_eq {γ₀ γ₁ γ₀' γ₁' : ℝ}
    (h₀ : dropoutProb γ₀ γ₁ 0 = dropoutProb γ₀' γ₁' 0)
    (h₁ : dropoutProb γ₀ γ₁ 1 = dropoutProb γ₀' γ₁' 1) : γ₀ = γ₀' ∧ γ₁ = γ₁' := by
  simp only [dropoutProb, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, mul_one,
    Real.sigmoid_inj] at h₀ h₁
  exact ⟨h₀, by linarith⟩

/-! ### One observed count given the cell type -/

/-- **Joint mass of the true count and the dropout indicator.** In the source's model, for one gene
in one cell of a known cell type, the true count `X` is negative binomial with overdispersion
(size) `φ` and mean `μ`, and given `X = x` the dropout indicator `Z` is Bernoulli with probability
`p(x) = σ(γ₀ + γ₁ x)` (`dropoutProb γ₀ γ₁ x`). With `z = true` for a dropout (`Z = 1`) and
`z = false` for none (`Z = 0`), the formula is `f_NB(x; μ, φ) p(x)` at `(x, true)` and
`f_NB(x; μ, φ) (1 - p(x))` at `(x, false)`, where `f_NB(x; μ, φ) = negBinomialReal φ μ x`. It is
defined for all real `φ`, `μ`, `γ₀` and `γ₁`; the model takes `φ > 0` and `μ ≥ 0`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def latentMass (φ μ γ₀ γ₁ : ℝ) (xz : ℕ × Bool) : ℝ :=
  negBinomialReal φ μ xz.1 *
    (if xz.2 then dropoutProb γ₀ γ₁ xz.1 else 1 - dropoutProb γ₀ γ₁ xz.1)

/-- **Observed count.** The observation map `Y = X (1 - Z)`, with the dropout indicator `Z` read
as `1` for `true` and `0` for `false`: a dropout records the count as zero, and otherwise the true
count is observed.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def observe (xz : ℕ × Bool) : ℕ := xz.1 * (1 - xz.2.toNat)

/-- **No dropout keeps the count.** Without dropout (`z = false`) the true count `x` is
observed. -/
@[simp]
theorem observe_false (x : ℕ) : observe (x, false) = x := by simp [observe]

/-- **A dropout records zero.** With a dropout (`z = true`) every true count `x` is observed as
zero. -/
@[simp]
theorem observe_true (x : ℕ) : observe (x, true) = 0 := by simp [observe]

/-- **Joint law of the true count and the dropout indicator.** The sum of point masses
`∑_{(x, z)} ENNReal.ofReal (latentMass φ μ γ₀ γ₁ (x, z)) • δ_{(x, z)}` over `ℕ × Bool`, where
`δ_{(x, z)}` is the Dirac measure at `(x, z)` and `ENNReal.ofReal` reads a negative value of the
formula as `0`. It is defined for all real `φ`, `μ`, `γ₀` and `γ₁`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def latentLaw (φ μ γ₀ γ₁ : ℝ) : Measure (ℕ × Bool) :=
  Measure.sum fun xz => ENNReal.ofReal (latentMass φ μ γ₀ γ₁ xz) • Measure.dirac xz

/-- **Law of one observed count given the cell type.** The image of `latentLaw φ μ γ₀ γ₁` under the
observation map `observe : (x, z) ↦ x (1 - z)`, that is, the law of `Y = X (1 - Z)` in the
source's model. It is defined for all real `φ`, `μ`, `γ₀` and `γ₁`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def entryLaw (φ μ γ₀ γ₁ : ℝ) : Measure ℕ := (latentLaw φ μ γ₀ γ₁).map observe

/-- **Dropout mass.** The series `∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ)` of the zero mass in
Eq. (1) of the source, with `f_NB(x; μ, φ) = negBinomialReal φ μ x`, written as a sum over `x + 1`
for `x ≥ 0`. It is a `tsum`, so its value is `0` when the series is not summable (Mathlib's
convention).

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def dropoutMass (φ μ γ₀ γ₁ : ℝ) : ℝ :=
  ∑' x : ℕ, dropoutProb γ₀ γ₁ (x + 1) * negBinomialReal φ μ (x + 1)

/-- **Observed count mass given the cell type.** The mass formula of Eq. (1) of the source for an
observed count `y` given the cell type, with overdispersion `φ`, mean `μ`, dropout intercept `γ₀`
and log-odds ratio `γ₁`:

`observedMass φ μ γ₀ γ₁ 0 = f_NB(0; μ, φ) + ∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ)`,

`observedMass φ μ γ₀ γ₁ y = (1 - σ(γ₀ + γ₁ y)) f_NB(y; μ, φ)` for `y > 0`,

with `f_NB(x; μ, φ) = negBinomialReal φ μ x` and the series `dropoutMass φ μ γ₀ γ₁` (a `tsum`). It
is defined for all real `φ`, `μ`, `γ₀` and `γ₁`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def observedMass (φ μ γ₀ γ₁ : ℝ) (y : ℕ) : ℝ :=
  if y = 0 then negBinomialReal φ μ 0 + dropoutMass φ μ γ₀ γ₁
  else (1 - dropoutProb γ₀ γ₁ y) * negBinomialReal φ μ y

section Entry

variable {φ μ : ℝ}

/-- `ℕ ⊕ ℕ` lists the pairs `(x, false)` and then the pairs `(x, true)`. -/
private def splitEquiv : ℕ ⊕ ℕ ≃ ℕ × Bool where
  toFun := Sum.elim (fun x => (x, false)) (fun x => (x, true))
  invFun xz := if xz.2 then Sum.inr xz.1 else Sum.inl xz.1
  left_inv s := by cases s <;> simp
  right_inv xz := by obtain ⟨x, _ | _⟩ := xz <;> simp

/-- A sum over `ℕ × Bool` splits into the sums over `z = false` and `z = true`. -/
private lemma hasSum_bool {f : ℕ × Bool → ℝ} {a b : ℝ} (ha : HasSum (fun x => f (x, false)) a)
    (hb : HasSum (fun x => f (x, true)) b) : HasSum f (a + b) :=
  splitEquiv.hasSum_iff.1 (HasSum.sum (f := f ∘ splitEquiv) ha hb)

/-- Weights in `[0, 1]` against the negative binomial masses are summable. -/
private lemma summable_mul_negBinomialReal (hφ : 0 < φ) (hμ : 0 ≤ μ) {c : ℕ → ℝ}
    (h₀ : ∀ x, 0 ≤ c x) (h₁ : ∀ x, c x ≤ 1) : Summable fun x => c x * negBinomialReal φ μ x :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (h₀ x) (negBinomialReal_nonneg hφ hμ x))
    (fun x => mul_le_of_le_one_left (negBinomialReal_nonneg hφ hμ x) (h₁ x))
    (hasSum_negBinomialReal hφ hμ).summable

/-- A moment `g` with weights in `[0, 1]` is summable when `g · f_NB` is. -/
private lemma summable_moment (hφ : 0 < φ) (hμ : 0 ≤ μ) {c g : ℕ → ℝ}
    (h₀ : ∀ x, 0 ≤ c x) (h₁ : ∀ x, c x ≤ 1) (hg : ∀ x, 0 ≤ g x)
    (hs : Summable fun x => g x * negBinomialReal φ μ x) :
    Summable fun x => g x * c x * negBinomialReal φ μ x :=
  Summable.of_nonneg_of_le
    (fun x => mul_nonneg (mul_nonneg (hg x) (h₀ x)) (negBinomialReal_nonneg hφ hμ x))
    (fun x => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (negBinomialReal_nonneg hφ hμ x) (h₁ x)) (hg x)) hs

/-- The dropout weights are summable against the negative binomial masses. -/
private lemma summable_dropout (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    Summable fun x => dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x :=
  summable_mul_negBinomialReal hφ hμ (fun x => (dropoutProb_pos γ₀ γ₁ x).le)
    (fun x => (dropoutProb_lt_one γ₀ γ₁ x).le)

/-- The retention weights are summable against the negative binomial masses. -/
private lemma summable_retain (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    Summable fun x => (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x :=
  summable_mul_negBinomialReal hφ hμ (fun x => sub_nonneg.2 (dropoutProb_lt_one γ₀ γ₁ x).le)
    (fun x => sub_le_self _ (dropoutProb_pos γ₀ γ₁ x).le)

/-- Retained and dropped masses add up to the negative binomial total mass one. -/
private lemma retain_add_dropout (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    ∑' x : ℕ, (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x +
      ∑' x : ℕ, dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x = 1 := by
  rw [← (summable_retain hφ hμ γ₀ γ₁).tsum_add (summable_dropout hφ hμ γ₀ γ₁)]
  calc ∑' x : ℕ, ((1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x +
        dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x)
      = ∑' x : ℕ, negBinomialReal φ μ x := tsum_congr fun x => by ring
    _ = 1 := (hasSum_negBinomialReal hφ hμ).tsum_eq

/-- **Joint mass is nonnegative.** For `φ > 0` and `μ ≥ 0` every joint mass of the true count and
the dropout indicator is nonnegative. -/
theorem latentMass_nonneg (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) (xz : ℕ × Bool) :
    0 ≤ latentMass φ μ γ₀ γ₁ xz := by
  refine mul_nonneg (negBinomialReal_nonneg hφ hμ _) ?_
  split
  · exact (dropoutProb_pos _ _ _).le
  · exact sub_nonneg.2 (dropoutProb_lt_one _ _ _).le

/-- **Normalization of the joint law.** For `φ > 0` and `μ ≥ 0` the joint masses of the true count
and the dropout indicator sum to one over all pairs `(x, z)`. -/
theorem hasSum_latentMass (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    HasSum (latentMass φ μ γ₀ γ₁) 1 := by
  have hf : (fun x => latentMass φ μ γ₀ γ₁ (x, false)) =
      fun x => (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x :=
    funext fun x => by simp [latentMass, mul_comm]
  have ht : (fun x => latentMass φ μ γ₀ γ₁ (x, true)) =
      fun x => dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x :=
    funext fun x => by simp [latentMass, mul_comm]
  have h := hasSum_bool (f := latentMass φ μ γ₀ γ₁)
    (by rw [hf]; exact (summable_retain hφ hμ γ₀ γ₁).hasSum)
    (by rw [ht]; exact (summable_dropout hφ hμ γ₀ γ₁).hasSum)
  rwa [retain_add_dropout hφ hμ γ₀ γ₁] at h

/-- **Observed mass split into retained counts and total dropout.** For `φ > 0` and `μ ≥ 0`,
`P(Y = y) = (1 - σ(γ₀ + γ₁ y)) f_NB(y; μ, φ) + [y = 0] ∑_x σ(γ₀ + γ₁ x) f_NB(x; μ, φ)`: a retained
count `y`, plus, at `y = 0`, every dropout, the count `x = 0` included. -/
theorem observedMass_eq (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) (y : ℕ) :
    observedMass φ μ γ₀ γ₁ y = (1 - dropoutProb γ₀ γ₁ y) * negBinomialReal φ μ y +
      if y = 0 then ∑' x : ℕ, dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x else 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h := (summable_dropout hφ hμ γ₀ γ₁).tsum_eq_zero_add
    rw [observedMass, ite_eq_left rfl, ite_eq_left rfl, h, dropoutMass]
    ring
  · rw [observedMass, ite_eq_right hy, ite_eq_right hy, add_zero]

/-- **The observed mass is nonnegative.** For `φ > 0` and `μ ≥ 0` every observed count has
nonnegative mass. -/
theorem observedMass_nonneg (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) (y : ℕ) :
    0 ≤ observedMass φ μ γ₀ γ₁ y := by
  rw [observedMass_eq hφ hμ]
  refine add_nonneg (mul_nonneg (sub_nonneg.2 (dropoutProb_lt_one _ _ _).le)
    (negBinomialReal_nonneg hφ hμ _)) ?_
  split
  · exact tsum_nonneg fun x => mul_nonneg (dropoutProb_pos _ _ _).le
      (negBinomialReal_nonneg hφ hμ x)
  · exact le_rfl

/-- **Normalization of the observed law.** For overdispersion `φ > 0`, mean `μ ≥ 0` and all real
dropout parameters `γ₀`, `γ₁`, the observed masses `P(Y = y)` sum to one over `y = 0, 1, 2, …`. -/
theorem hasSum_observedMass (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    HasSum (observedMass φ μ γ₀ γ₁) 1 := by
  have h := (summable_retain hφ hμ γ₀ γ₁).hasSum.add
    (hasSum_ite_eq 0 (∑' x : ℕ, dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x))
  rwa [← funext (observedMass_eq hφ hμ γ₀ γ₁), retain_add_dropout hφ hμ γ₀ γ₁] at h

/-- **Summing the latent count out.** For `φ > 0`, `μ ≥ 0` and every count `y`, the joint masses of
the pairs `(x, z)` with `x (1 - z) = y` (`observe`) sum to the observed mass `P(Y = y)`. At `y = 0`
these are the biological zero `(0, false)`, the dropped zero `(0, true)` and the dropouts
`(x, true)` of positive counts; at `y > 0` only the retained count `(y, false)`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem hasSum_latentMass_fiber (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) (y : ℕ) :
    HasSum (fun xz : ℕ × Bool => if observe xz = y then latentMass φ μ γ₀ γ₁ xz else 0)
      (observedMass φ μ γ₀ γ₁ y) := by
  rw [observedMass_eq hφ hμ]
  refine hasSum_bool ?_ ?_
  · convert hasSum_single (f := fun x : ℕ =>
        if observe (x, false) = y then latentMass φ μ γ₀ γ₁ (x, false) else 0) y
      (fun x hx => by simp [hx]) using 1
    simp [latentMass, mul_comm]
  · rcases eq_or_ne y 0 with rfl | hy
    · simpa [latentMass, mul_comm] using (summable_dropout hφ hμ γ₀ γ₁).hasSum
    · simp [Ne.symm hy, hy]

/-- **Observed mass as a measure.** For `φ > 0` and `μ ≥ 0` the law of the observed count gives the
count `y` the measure `ENNReal.ofReal (P(Y = y))`. -/
theorem entryLaw_singleton (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) (y : ℕ) :
    entryLaw φ μ γ₀ γ₁ {y} = ENNReal.ofReal (observedMass φ μ γ₀ γ₁ y) := by
  have hm : Measurable observe := measurable_of_countable _
  rw [entryLaw, Measure.map_apply hm (measurableSet_singleton y), latentLaw,
    Measure.sum_apply _ (hm (measurableSet_singleton y)),
    ← (hasSum_latentMass_fiber hφ hμ γ₀ γ₁ y).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun xz => by split <;> simp [latentMass_nonneg hφ hμ])
      (hasSum_latentMass_fiber hφ hμ γ₀ γ₁ y).summable]
  refine tsum_congr fun xz => ?_
  by_cases h : observe xz = y <;> simp [h, Measure.dirac_apply, Set.indicator]

/-- **The observed law has the BUSseq masses.** For overdispersion `φ > 0`, mean `μ ≥ 0` and all
real `γ₀`, `γ₁`, the law of `Y = X (1 - Z)` gives every count `y` the probability
`observedMass φ μ γ₀ γ₁ y`: `f_NB(0; μ, φ) + ∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ)` at `y = 0` and
`(1 - σ(γ₀ + γ₁ y)) f_NB(y; μ, φ)` at `y > 0`. -/
theorem entryLaw_real_singleton (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) (y : ℕ) :
    (entryLaw φ μ γ₀ γ₁).real {y} = observedMass φ μ γ₀ γ₁ y := by
  rw [measureReal_def, entryLaw_singleton hφ hμ,
    ENNReal.toReal_ofReal (observedMass_nonneg hφ hμ _ _ _)]

/-- **The observed law as a sum of point masses.** For `φ > 0` and `μ ≥ 0` the law of the observed
count is the sum of the point masses at the counts `y`, each weighted by `P(Y = y)`. -/
theorem entryLaw_eq_sum_dirac (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    entryLaw φ μ γ₀ γ₁ =
      Measure.sum fun y => ENNReal.ofReal (observedMass φ μ γ₀ γ₁ y) • Measure.dirac y :=
  Measure.ext_of_singleton fun y => by
    rw [entryLaw_singleton hφ hμ, Measure.sum_smul_dirac_singleton]

/-- **The observed law is a probability law.** For `φ > 0`, `μ ≥ 0` and all real `γ₀`, `γ₁`, the
law of the observed count has total mass one. -/
theorem isProbabilityMeasure_entryLaw (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    IsProbabilityMeasure (entryLaw φ μ γ₀ γ₁) := by
  rw [entryLaw_eq_sum_dirac hφ hμ]
  exact (hasSum_observedMass hφ hμ γ₀ γ₁).isProbabilityMeasure_sum_dirac
    (observedMass_nonneg hφ hμ γ₀ γ₁)

/-! ### Zeros: biological zeros and dropouts -/

/-- **Observed zero mass.** For every overdispersion `φ`, mean `μ` and dropout parameters, the
observed zero mass is the biological-zero mass `(φ / (μ + φ)) ^ φ` plus the dropout mass
`∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ)`. -/
theorem observedMass_zero (γ₀ γ₁ : ℝ) :
    observedMass φ μ γ₀ γ₁ 0 = (φ / (μ + φ)) ^ φ + dropoutMass φ μ γ₀ γ₁ := by
  rw [observedMass, ite_eq_left rfl, negBinomialReal_zero, add_comm μ φ]

/-- **Observed positive counts.** For every overdispersion `φ`, mean `μ`, dropout parameters and
count `y ≠ 0`, `P(Y = y) = (1 - σ(γ₀ + γ₁ y)) f_NB(y; μ, φ)`. -/
theorem observedMass_of_ne_zero (γ₀ γ₁ : ℝ) {y : ℕ} (hy : y ≠ 0) :
    observedMass φ μ γ₀ γ₁ y = (1 - dropoutProb γ₀ γ₁ y) * negBinomialReal φ μ y := by
  rw [observedMass, ite_eq_right hy]

/-- **Zero mean gives only zeros.** For `φ > 0`, mean `μ = 0` and all real `γ₀`, `γ₁`, the true
count is `0`, so `P(Y = 0) = 1` and `P(Y = y) = 0` for `y > 0`, whatever the dropout curve. -/
theorem observedMass_mean_zero (hφ : 0 < φ) (γ₀ γ₁ : ℝ) (y : ℕ) :
    observedMass φ 0 γ₀ γ₁ y = if y = 0 then 1 else 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [observedMass, dropoutMass, negBinomialReal_mean_zero hφ]
  · simp [observedMass_of_ne_zero γ₀ γ₁ hy, negBinomialReal_mean_zero hφ, hy]

/-- **Dropout events have positive probability.** For `φ > 0` and `μ > 0` the probability that an
expressed gene is recorded as zero, `∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ)`, is positive. -/
theorem dropoutMass_pos (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ γ₁ : ℝ) : 0 < dropoutMass φ μ γ₀ γ₁ :=
  ((summable_nat_add_iff 1).2 (summable_dropout hφ hμ.le γ₀ γ₁)).tsum_pos
    (fun _ => mul_nonneg (dropoutProb_pos _ _ _).le (negBinomialReal_nonneg hφ hμ.le _)) 0
    (mul_pos (dropoutProb_pos _ _ _) (negBinomialReal_pos hφ hμ _))

/-- **Dropout inflates the zero mass.** For `φ > 0` and `μ > 0`, the observed zero mass `P(Y = 0)`
exceeds the negative binomial zero mass `P(X = 0) = (φ / (μ + φ)) ^ φ`. -/
theorem negBinomialReal_zero_lt_observedMass_zero (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ γ₁ : ℝ) :
    negBinomialReal φ μ 0 < observedMass φ μ γ₀ γ₁ 0 := by
  rw [observedMass, ite_eq_left rfl]
  exact lt_add_of_pos_right _ (dropoutMass_pos hφ hμ γ₀ γ₁)

/-- **More zeros than a Poisson law.** For `φ > 0` and `μ > 0`, the observed zero mass exceeds
`e^{-μ}`, the zero mass of the Poisson law with the same mean `μ` as the true count. -/
theorem exp_neg_lt_observedMass_zero (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ γ₁ : ℝ) :
    Real.exp (-μ) < observedMass φ μ γ₀ γ₁ 0 :=
  (exp_neg_le_negBinomialReal_zero hφ hμ.le).trans_lt
    (negBinomialReal_zero_lt_observedMass_zero hφ hμ γ₀ γ₁)

/-- **Every count is observed with positive probability.** For `φ > 0`, `μ > 0` and all real
`γ₀`, `γ₁`, every count `y`, zero included, has positive observed mass. -/
theorem observedMass_pos (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ γ₁ : ℝ) (y : ℕ) :
    0 < observedMass φ μ γ₀ γ₁ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact (negBinomialReal_pos hφ hμ 0).trans
      (negBinomialReal_zero_lt_observedMass_zero hφ hμ γ₀ γ₁)
  · rw [observedMass_of_ne_zero γ₀ γ₁ hy]
    exact mul_pos (sub_pos.2 (dropoutProb_lt_one _ _ _)) (negBinomialReal_pos hφ hμ _)

/-- **Not every observation is zero.** For `φ > 0` and `μ > 0` the observed zero mass is below
one. -/
theorem observedMass_zero_lt_one (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ γ₁ : ℝ) :
    observedMass φ μ γ₀ γ₁ 0 < 1 := by
  have h := sum_le_hasSum {0, 1} (fun y _ => observedMass_nonneg hφ hμ.le γ₀ γ₁ y)
    (hasSum_observedMass hφ hμ.le γ₀ γ₁)
  rw [Finset.sum_pair zero_ne_one] at h
  linarith [observedMass_pos hφ hμ γ₀ γ₁ 1]

/-- **An observed zero is a dropout with probability strictly between zero and one.** For `φ > 0`
and `μ > 0`, the conditional probability that an observed zero comes from a dropout of a positive
count, `∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ) / P(Y = 0)`, lies in the open interval `(0, 1)`: an
observed zero can be either a biological zero or a dropout. -/
theorem dropoutMass_div_observedMass_zero_mem_Ioo (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ γ₁ : ℝ) :
    dropoutMass φ μ γ₀ γ₁ / observedMass φ μ γ₀ γ₁ 0 ∈ Set.Ioo 0 1 := by
  have hD := dropoutMass_pos hφ hμ γ₀ γ₁
  have h0 := negBinomialReal_pos hφ hμ 0
  have hY : observedMass φ μ γ₀ γ₁ 0 = negBinomialReal φ μ 0 + dropoutMass φ μ γ₀ γ₁ := by
    rw [observedMass, ite_eq_left rfl]
  rw [hY]
  exact ⟨div_pos hD (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-! ### Moments -/

/-- A moment that vanishes at `0` sees the observed law as the retained negative binomial law. -/
private lemma mul_observedMass (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) {g : ℕ → ℝ} (hg : g 0 = 0)
    (y : ℕ) : g y * observedMass φ μ γ₀ γ₁ y =
      g y * (1 - dropoutProb γ₀ γ₁ y) * negBinomialReal φ μ y := by
  rw [observedMass_eq hφ hμ]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hg]
  · rw [ite_eq_right hy, add_zero, mul_assoc]

/-- **Observed mean.** For `φ > 0`, `μ ≥ 0` and all real `γ₀`, `γ₁`, the observed count has mean
`E Y = ∑_x x (1 - σ(γ₀ + γ₁ x)) f_NB(x; μ, φ)`. -/
theorem hasSum_mul_observedMass (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    HasSum (fun y : ℕ => (y : ℝ) * observedMass φ μ γ₀ γ₁ y)
      (∑' x : ℕ, (x : ℝ) * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x) := by
  rw [funext (mul_observedMass hφ hμ γ₀ γ₁ (g := fun y : ℕ => (y : ℝ)) Nat.cast_zero)]
  exact (summable_moment hφ hμ (fun x => sub_nonneg.2 (dropoutProb_lt_one γ₀ γ₁ x).le)
    (fun x => sub_le_self _ (dropoutProb_pos γ₀ γ₁ x).le) (fun x => Nat.cast_nonneg x)
    (hasSum_mul_negBinomialReal hφ hμ).summable).hasSum

/-- **Observed second moment.** For `φ > 0`, `μ ≥ 0` and all real `γ₀`, `γ₁`, the observed count
has second moment `E Y² = ∑_x x² (1 - σ(γ₀ + γ₁ x)) f_NB(x; μ, φ)`. -/
theorem hasSum_sq_mul_observedMass (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    HasSum (fun y : ℕ => (y : ℝ) ^ 2 * observedMass φ μ γ₀ γ₁ y)
      (∑' x : ℕ, (x : ℝ) ^ 2 * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x) := by
  rw [funext (mul_observedMass hφ hμ γ₀ γ₁ (g := fun y : ℕ => (y : ℝ) ^ 2) (by simp))]
  exact (summable_moment hφ hμ (fun x => sub_nonneg.2 (dropoutProb_lt_one γ₀ γ₁ x).le)
    (fun x => sub_le_self _ (dropoutProb_pos γ₀ γ₁ x).le) (fun x => sq_nonneg (x : ℝ))
    (hasSum_sq_negBinomialReal hφ hμ).summable).hasSum

/-- **Mean lost to dropout.** For `φ > 0`, `μ ≥ 0` and all real `γ₀`, `γ₁`, the observed mean and
the mean count lost to dropout, `∑_x x σ(γ₀ + γ₁ x) f_NB(x; μ, φ)`, add up to the true mean `μ`. -/
theorem observedMean_add_droppedMean (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    ∑' x : ℕ, (x : ℝ) * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x +
      ∑' x : ℕ, (x : ℝ) * dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x = μ := by
  have hs := (hasSum_mul_negBinomialReal hφ hμ).summable
  have h₁ := summable_moment hφ hμ (fun x => sub_nonneg.2 (dropoutProb_lt_one γ₀ γ₁ x).le)
    (fun x => sub_le_self _ (dropoutProb_pos γ₀ γ₁ x).le) (fun x => Nat.cast_nonneg x) hs
  have h₂ := summable_moment hφ hμ (fun x => (dropoutProb_pos γ₀ γ₁ x).le)
    (fun x => (dropoutProb_lt_one γ₀ γ₁ x).le) (fun x => Nat.cast_nonneg x) hs
  rw [← h₁.tsum_add h₂]
  calc ∑' x : ℕ, ((x : ℝ) * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x +
        (x : ℝ) * dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x)
      = ∑' x : ℕ, (x : ℝ) * negBinomialReal φ μ x := tsum_congr fun x => by ring
    _ = μ := (hasSum_mul_negBinomialReal hφ hμ).tsum_eq

/-- **Dropout lowers the mean.** For `φ > 0` and `μ > 0`, the observed mean
`∑_x x (1 - σ(γ₀ + γ₁ x)) f_NB(x; μ, φ)` is strictly below the true mean `μ`. -/
theorem observedMean_lt (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ γ₁ : ℝ) :
    ∑' x : ℕ, (x : ℝ) * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x < μ := by
  have h₂ := summable_moment hφ hμ.le (fun x => (dropoutProb_pos γ₀ γ₁ x).le)
    (fun x => (dropoutProb_lt_one γ₀ γ₁ x).le) (fun x => Nat.cast_nonneg x)
    (hasSum_mul_negBinomialReal hφ hμ.le).summable
  have hpos : 0 < ∑' x : ℕ, (x : ℝ) * dropoutProb γ₀ γ₁ x * negBinomialReal φ μ x :=
    h₂.tsum_pos (fun x => mul_nonneg (mul_nonneg (Nat.cast_nonneg x) (dropoutProb_pos _ _ _).le)
      (negBinomialReal_nonneg hφ hμ.le x)) 1
      (by simpa using mul_pos (dropoutProb_pos γ₀ γ₁ 1) (negBinomialReal_pos hφ hμ 1))
  linarith [observedMean_add_droppedMean hφ hμ.le γ₀ γ₁]

/-- A nonnegative moment whose mass-weighted values sum to `m` is integrable against the observed
law, with integral `m`. -/
private lemma integrable_and_integral_entryLaw (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ)
    {f : ℕ → ℝ} {m : ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : HasSum (fun k => f k * observedMass φ μ γ₀ γ₁ k) m) :
    Integrable f (entryLaw φ μ γ₀ γ₁) ∧ ∫ k, f k ∂entryLaw φ μ γ₀ γ₁ = m := by
  have hn (k : ℕ) := observedMass_nonneg hφ hμ γ₀ γ₁ k
  have hsum : Summable fun k : ℕ =>
      (ENNReal.ofReal (observedMass φ μ γ₀ γ₁ k)).toReal * ‖f k‖ := by
    simpa only [ENNReal.toReal_ofReal (hn _), Real.norm_of_nonneg (hf _), mul_comm]
      using hs.summable
  rw [entryLaw_eq_sum_dirac hφ hμ]
  refine ⟨integrable_sum_dirac (x := id) (fun _ => ENNReal.ofReal_ne_top) hsum, ?_⟩
  refine (hasSum_integral_sum_dirac (f := f) (x := id) (fun _ => ENNReal.ofReal_ne_top)
    hsum).unique ?_
  simpa only [id_eq, ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm] using hs

/-- **Observed mean as an integral.** For `φ > 0`, `μ ≥ 0` and all real `γ₀`, `γ₁`,
`∫ y d(entryLaw) = ∑_x x (1 - σ(γ₀ + γ₁ x)) f_NB(x; μ, φ)`. -/
theorem integral_entryLaw (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    ∫ y, (y : ℝ) ∂entryLaw φ μ γ₀ γ₁ =
      ∑' x : ℕ, (x : ℝ) * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x :=
  (integrable_and_integral_entryLaw hφ hμ γ₀ γ₁ (fun k => Nat.cast_nonneg k)
    (hasSum_mul_observedMass hφ hμ γ₀ γ₁)).2

/-- **Observed variance.** For `φ > 0`, `μ ≥ 0` and all real `γ₀`, `γ₁`, the observed count has
variance `Var Y = ∑_x x² (1 - p(x)) f_NB(x; μ, φ) - (∑_x x (1 - p(x)) f_NB(x; μ, φ))²` with
`p(x) = σ(γ₀ + γ₁ x)`. -/
theorem variance_entryLaw (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ γ₁ : ℝ) :
    variance (fun y : ℕ => (y : ℝ)) (entryLaw φ μ γ₀ γ₁) =
      ∑' x : ℕ, (x : ℝ) ^ 2 * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x -
        (∑' x : ℕ, (x : ℝ) * (1 - dropoutProb γ₀ γ₁ x) * negBinomialReal φ μ x) ^ 2 := by
  have := isProbabilityMeasure_entryLaw hφ hμ γ₀ γ₁
  obtain ⟨hi, he⟩ := integrable_and_integral_entryLaw hφ hμ γ₀ γ₁
    (fun k : ℕ => sq_nonneg (k : ℝ)) (hasSum_sq_mul_observedMass hφ hμ γ₀ γ₁)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi),
    integral_entryLaw hφ hμ γ₀ γ₁]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂entryLaw φ μ γ₀ γ₁) - _ = _
  rw [he]

/-! ### Constant dropout -/

/-- **Constant dropout is zero-inflated negative binomial.** For `φ > 0`, `μ ≥ 0`, a real
intercept `γ₀` and log-odds ratio `γ₁ = 0`, the dropout probability is the constant `σ(γ₀)`, and
the observed count law is the zero-inflated negative binomial law with gate `σ(γ₀)`, size `φ` and
mean `μ`: `P(Y = y) = [y = 0] σ(γ₀) + (1 - σ(γ₀)) f_NB(y; μ, φ)`. -/
theorem entryLaw_eq_zinbMeasure (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ : ℝ) :
    entryLaw φ μ γ₀ 0 = zinbMeasure (unitInterval.sigmoid γ₀) φ μ := by
  have := isProbabilityMeasure_entryLaw hφ hμ γ₀ 0
  have := isProbabilityMeasure_zinbMeasure (unitInterval.sigmoid γ₀) hφ hμ
  refine Measure.ext_of_singleton fun y => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, entryLaw_real_singleton hφ hμ,
    zinbMeasure_real_singleton _ hφ hμ]
  have hp : ((unitInterval.sigmoid γ₀ : unitInterval) : ℝ) = Real.sigmoid γ₀ := rfl
  have hd (x : ℕ) : dropoutProb γ₀ 0 x = Real.sigmoid γ₀ := by simp [dropoutProb]
  rw [hp]
  rcases eq_or_ne y 0 with rfl | hy
  · have hs := (hasSum_negBinomialReal hφ hμ).summable
    have htail : ∑' x : ℕ, negBinomialReal φ μ (x + 1) = 1 - negBinomialReal φ μ 0 := by
      rw [← (hasSum_negBinomialReal hφ hμ).tsum_eq, hs.tsum_eq_zero_add]
      ring
    rw [observedMass, ite_eq_left rfl, ite_eq_left rfl, dropoutMass]
    simp only [hd, tsum_mul_left, htail]
    ring
  · rw [observedMass_of_ne_zero γ₀ 0 hy, ite_eq_right hy, hd, zero_add]

/-- **Mean under constant dropout.** For `φ > 0`, `μ ≥ 0`, a real intercept `γ₀` and log-odds ratio
`γ₁ = 0`, the observed count has mean `(1 - σ(γ₀)) μ`. -/
theorem integral_entryLaw_of_gamma₁_eq_zero (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ : ℝ) :
    ∫ y, (y : ℝ) ∂entryLaw φ μ γ₀ 0 = (1 - Real.sigmoid γ₀) * μ := by
  rw [entryLaw_eq_zinbMeasure hφ hμ, integral_zinbMeasure _ hφ hμ]
  rfl

/-- **Variance under constant dropout.** For `φ > 0`, `μ ≥ 0`, a real intercept `γ₀` and log-odds
ratio `γ₁ = 0`, the observed count has variance
`(1 - σ(γ₀)) (μ + μ² / φ) + σ(γ₀) (1 - σ(γ₀)) μ²`. -/
theorem variance_entryLaw_of_gamma₁_eq_zero (hφ : 0 < φ) (hμ : 0 ≤ μ) (γ₀ : ℝ) :
    variance (fun y : ℕ => (y : ℝ)) (entryLaw φ μ γ₀ 0) =
      (1 - Real.sigmoid γ₀) * (μ + μ ^ 2 / φ) +
        Real.sigmoid γ₀ * (1 - Real.sigmoid γ₀) * μ ^ 2 := by
  rw [entryLaw_eq_zinbMeasure hφ hμ, variance_zinbMeasure _ hφ hμ]
  rfl

/-- **Observed overdispersion under constant dropout.** For `φ > 0`, `μ > 0`, a real intercept
`γ₀` and log-odds ratio `γ₁ = 0`, the variance of the observed count exceeds its mean:
`(1 - σ(γ₀)) μ < (1 - σ(γ₀)) (μ + μ² / φ) + σ(γ₀) (1 - σ(γ₀)) μ²`. -/
theorem integral_entryLaw_lt_variance_of_gamma₁_eq_zero (hφ : 0 < φ) (hμ : 0 < μ) (γ₀ : ℝ) :
    ∫ y, (y : ℝ) ∂entryLaw φ μ γ₀ 0 < variance (fun y : ℕ => (y : ℝ)) (entryLaw φ μ γ₀ 0) := by
  rw [integral_entryLaw_of_gamma₁_eq_zero hφ hμ.le, variance_entryLaw_of_gamma₁_eq_zero hφ hμ.le]
  have h1 : 0 < 1 - Real.sigmoid γ₀ := sub_pos.2 (Real.sigmoid_lt_one γ₀)
  have h2 : 0 < μ ^ 2 / φ := by positivity
  nlinarith [Real.sigmoid_pos γ₀, mul_pos h1 h2, mul_pos (mul_pos (Real.sigmoid_pos γ₀) h1)
    (pow_pos hμ 2)]

end Entry

/-! ### The BUSseq model -/

/-- **BUSseq parameters.** For `B` batches, `K` cell types, `G` genes and `n b` cells in batch `b`
(indices start at `0`, so the source's first batch, cell type and cell are index `0`):
cell-type proportions `π b k` (nonnegative, summing to one in each batch), baseline log expression
`α g`, cell-type effects `β g k`, location batch effects `ν b g`, cell size factors `δ b i`,
overdispersions `φ b g > 0`, and dropout intercepts `γ₀ b` and log-odds ratios `γ₁ b` (all
real). The baseline constraints of the source fix the first cell type, `β g 0 = 0`, the first
(reference) batch, `ν 0 g = 0`, and the first cell of every batch, `δ b 0 = 0`, each required only
when that index exists (`K ≥ 1`, `B ≥ 1`, `n b ≥ 1`). A batch may have no cells (`n b = 0`).

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
structure Params (B K G : ℕ) (n : Fin B → ℕ) where
  /-- The probability `π b k` that a cell of batch `b` has cell type `k`. -/
  π : Fin B → Fin K → ℝ
  /-- The log-scale baseline expression `α g` of gene `g`. -/
  α : Fin G → ℝ
  /-- The effect `β g k` of cell type `k` on the log mean of gene `g`. -/
  β : Fin G → Fin K → ℝ
  /-- The location batch effect `ν b g` of batch `b` on the log mean of gene `g`. -/
  ν : Fin B → Fin G → ℝ
  /-- The size factor `δ b i` of cell `i` of batch `b`. -/
  δ : (b : Fin B) → Fin (n b) → ℝ
  /-- The overdispersion (negative binomial size) `φ b g` of gene `g` in batch `b`. -/
  φ : Fin B → Fin G → ℝ
  /-- The dropout intercept `γ₀ b` of batch `b`. -/
  γ₀ : Fin B → ℝ
  /-- The dropout log-odds ratio `γ₁ b` of batch `b`. -/
  γ₁ : Fin B → ℝ
  /-- Cell-type proportions are nonnegative. -/
  π_nonneg : ∀ b k, 0 ≤ π b k
  /-- Cell-type proportions sum to one in every batch. -/
  sum_π : ∀ b, ∑ k, π b k = 1
  /-- Overdispersions are positive. -/
  φ_pos : ∀ b g, 0 < φ b g
  /-- The first cell type is the baseline: `β g 0 = 0`. -/
  β_first : ∀ g (hK : 0 < K), β g ⟨0, hK⟩ = 0
  /-- The first batch is the reference batch: `ν 0 g = 0`. -/
  ν_first : ∀ g (hB : 0 < B), ν ⟨0, hB⟩ g = 0
  /-- The first cell of every batch has size factor `δ b 0 = 0`. -/
  δ_first : ∀ b (hb : 0 < n b), δ b ⟨0, hb⟩ = 0

namespace Params

variable {B K G : ℕ} {n : Fin B → ℕ} (P : Params B K G n)

/-- **Log-linear mean.** The log mean `log μ_{bigk} = α g + β g k + ν b g + δ b i` of the true
count of gene `g` in cell `i` of batch `b` when the cell has type `k`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def logMean (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) : ℝ :=
  P.α g + P.β g k + P.ν b g + P.δ b i

/-- **Mean expression.** The mean `μ_{bigk} = exp(α g + β g k + ν b g + δ b i)` of the true count of
gene `g` in cell `i` of batch `b` when the cell has type `k`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def mean (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) : ℝ :=
  Real.exp (P.logMean b i g k)

/-- **BUSseq means are positive.** For every batch `b`, cell `i`, gene `g` and cell type `k`,
`0 < μ_{bigk}`. -/
theorem mean_pos (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) : 0 < P.mean b i g k :=
  Real.exp_pos _

/-- **Cell-type contrasts are the same in every batch.** For every batch `b`, cell `i`, gene `g`
and cell types `k`, `k'`, the difference of log means
`log μ_{bigk} - log μ_{bigk'} = β g k - β g k'` depends neither on the batch nor on the cell.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Results,
“Valid experimental designs for scRNA-seq experiments”,
https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem logMean_sub_logMean (b : Fin B) (i : Fin (n b)) (g : Fin G) (k k' : Fin K) :
    P.logMean b i g k - P.logMean b i g k' = P.β g k - P.β g k' := by
  simp only [logMean]
  ring

/-- **Mean ratios between cell types.** For every batch `b`, cell `i`, gene `g` and cell types
`k`, `k'`, the ratio of means is `μ_{bigk} / μ_{bigk'} = exp(β g k) / exp(β g k')`, the same in
every batch and cell. -/
theorem mean_div_mean (b : Fin B) (i : Fin (n b)) (g : Fin G) (k k' : Fin K) :
    P.mean b i g k / P.mean b i g k' = Real.exp (P.β g k) / Real.exp (P.β g k') := by
  rw [mean, mean, ← Real.exp_sub, logMean_sub_logMean, Real.exp_sub]

/-- **The means determine the log-linear effects.** Let `P` and `P'` be BUSseq parameters for the
same `B > 0` batches, `K > 0` cell types and `G > 0` genes, with at least one cell in every batch.
If all their means agree, `μ_{bigk} = μ'_{bigk}`, then under the baseline constraints they have the
same baseline expression `α`, cell-type effects `β`, batch effects `ν` and size factors `δ`. -/
theorem effects_eq_of_mean_eq {P P' : Params B K G n} (hB : 0 < B) (hK : 0 < K) (hG : 0 < G)
    (hn : ∀ b, 0 < n b) (h : ∀ b i g k, P.mean b i g k = P'.mean b i g k) :
    P.α = P'.α ∧ P.β = P'.β ∧ P.ν = P'.ν ∧ P.δ = P'.δ := by
  have hl : ∀ b i g k, P.logMean b i g k = P'.logMean b i g k := fun b i g k =>
    Real.exp_injective (h b i g k)
  have hα : P.α = P'.α := funext fun g => by
    have := hl ⟨0, hB⟩ ⟨0, hn _⟩ g ⟨0, hK⟩
    simp only [logMean, P.β_first g hK, P'.β_first g hK, P.ν_first g hB, P'.ν_first g hB,
      P.δ_first _ (hn _), P'.δ_first _ (hn _), add_zero] at this
    exact this
  have hβ : P.β = P'.β := funext fun g => funext fun k => by
    have := hl ⟨0, hB⟩ ⟨0, hn _⟩ g k
    simp only [logMean, P.ν_first g hB, P'.ν_first g hB, P.δ_first _ (hn _),
      P'.δ_first _ (hn _), hα] at this
    linarith
  have hν : P.ν = P'.ν := funext fun b => funext fun g => by
    have := hl b ⟨0, hn b⟩ g ⟨0, hK⟩
    simp only [logMean, P.β_first g hK, P'.β_first g hK, P.δ_first b (hn b),
      P'.δ_first b (hn b), hα] at this
    linarith
  refine ⟨hα, hβ, hν, funext fun b => funext fun i => ?_⟩
  have := hl b i ⟨0, hG⟩ ⟨0, hK⟩
  simp only [logMean, hα, hβ, hν] at this
  linarith

/-- **Observed count law in the model.** The law `entryLaw (φ b g) (μ_{bigk}) (γ₀ b) (γ₁ b)` of the
observed count of gene `g` in cell `i` of batch `b` given cell type `k`, with the mean
`μ_{bigk} = exp(α g + β g k + ν b g + δ b i)` (`P.mean b i g k`).

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def entry (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) : Measure ℕ :=
  entryLaw (P.φ b g) (P.mean b i g k) (P.γ₀ b) (P.γ₁ b)

/-- **Observed count mass in the model.** The source's mass `P(Y_{big} = y | W_{bi} = k, Θ)` of
Eq. (1), as the formula `observedMass (φ b g) (μ_{bigk}) (γ₀ b) (γ₁ b) y` with
`μ_{bigk} = exp(α g + β g k + ν b g + δ b i)`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def entryMass (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) (y : ℕ) : ℝ :=
  observedMass (P.φ b g) (P.mean b i g k) (P.γ₀ b) (P.γ₁ b) y

instance (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) :
    IsProbabilityMeasure (P.entry b i g k) :=
  isProbabilityMeasure_entryLaw (P.φ_pos b g) (P.mean_pos b i g k).le _ _

/-- **Observed zero in the model.** For every batch `b`, cell `i`, gene `g` and cell type `k`,
writing `μ = exp(α g + β g k + ν b g + δ b i)`,
`P(Y_{big} = 0 | W_{bi} = k) = f_NB(0; μ, φ b g) + ∑_{x ≥ 1} σ(γ₀ b + γ₁ b x) f_NB(x; μ, φ b g)`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem entryMass_zero (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) :
    P.entryMass b i g k 0 =
      negBinomialReal (P.φ b g) (Real.exp (P.α g + P.β g k + P.ν b g + P.δ b i)) 0 +
        ∑' x : ℕ, Real.sigmoid (P.γ₀ b + P.γ₁ b * (x + 1)) *
          negBinomialReal (P.φ b g) (Real.exp (P.α g + P.β g k + P.ν b g + P.δ b i)) (x + 1) := by
  simp [entryMass, observedMass, dropoutMass, dropoutProb, mean, logMean]

/-- **Observed positive count in the model.** For every batch `b`, cell `i`, gene `g`, cell type
`k` and count `y > 0`, writing `μ = exp(α g + β g k + ν b g + δ b i)`,
`P(Y_{big} = y | W_{bi} = k) = (1 - σ(γ₀ b + γ₁ b y)) f_NB(y; μ, φ b g)`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem entryMass_of_pos (b : Fin B) (i : Fin (n b)) (g : Fin G) (k : Fin K) {y : ℕ}
    (hy : 0 < y) :
    P.entryMass b i g k y = (1 - Real.sigmoid (P.γ₀ b + P.γ₁ b * y)) *
      negBinomialReal (P.φ b g) (Real.exp (P.α g + P.β g k + P.ν b g + P.δ b i)) y := by
  rw [entryMass, observedMass_of_ne_zero _ _ hy.ne']
  rfl

/-- **Cell law: a mixture over cell types.** The mixture
`∑_k ENNReal.ofReal (π b k) • Measure.pi (fun g => P.entry b i g k)` on the count vectors
`(Y_{big})_g` of cell `i` of batch `b`: in the source's model the cell type is `k` with
probability `π b k` and, given the type, the genes are independent with laws `P.entry b i g k`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def cellLaw (b : Fin B) (i : Fin (n b)) : Measure (Fin G → ℕ) :=
  ∑ k, ENNReal.ofReal (P.π b k) • Measure.pi fun g => P.entry b i g k

/-- **Cell mass.** The source's mixture formula `∑_k π b k ∏_g P(Y_{big} = y g | W_{bi} = k)` for
the observed counts `y` of cell `i` of batch `b` (Eq. (1)), with each factor
`P(Y_{big} = y g | W_{bi} = k)` the formula `P.entryMass b i g k (y g)`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def cellMass (b : Fin B) (i : Fin (n b)) (y : Fin G → ℕ) : ℝ :=
  ∑ k, P.π b k * ∏ g, P.entryMass b i g k (y g)

instance (b : Fin B) (i : Fin (n b)) : IsProbabilityMeasure (P.cellLaw b i) := by
  constructor
  simp only [cellLaw, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => P.π_nonneg b k, P.sum_π b, ENNReal.ofReal_one]

/-- **Cell-type mixture identity.** The law of the observed counts of cell `i` of batch `b` gives
the count vector `y` the probability `∑_k π b k ∏_g P(Y_{big} = y g | W_{bi} = k)`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem cellLaw_real_singleton (b : Fin B) (i : Fin (n b)) (y : Fin G → ℕ) :
    (P.cellLaw b i).real {y} = P.cellMass b i y := by
  rw [measureReal_def, cellLaw]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Set.univ_pi_singleton y]
  simp only [Measure.pi_pi]
  rw [ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun g _ => measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.π_nonneg b k), ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [← measureReal_def]
  exact entryLaw_real_singleton (P.φ_pos b g) (P.mean_pos b i g k).le _ _ _

/-- **Observed-data likelihood.** For observed counts `y b i g`, the source's
`L_o(Θ | y) = ∏_b ∏_i ∑_k π b k ∏_g P(Y_{big} = y b i g | W_{bi} = k, Θ)` of Eq. (1), as the
product `∏_b ∏_i P.cellMass b i (y b i)` of cell masses; with no batches or no cells it is the
empty product `1`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def likelihood (y : (b : Fin B) → Fin (n b) → Fin G → ℕ) : ℝ :=
  ∏ b, ∏ i, P.cellMass b i (y b i)

/-- **Law of the whole count array.** The product `Measure.pi (fun c => P.cellLaw c.1 c.2)` of the
cell laws over the pairs `c = (b, i)` of a batch and a cell of that batch (the source's
independent cells).

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
def dataLaw : Measure ((c : Σ b, Fin (n b)) → Fin G → ℕ) :=
  Measure.pi fun c => P.cellLaw c.1 c.2

/-- **The likelihood is the probability of the data.** The law of the whole count array gives the
observed array `y` the probability `L_o(Θ | y) = ∏_b ∏_i ∑_k π b k ∏_g P(Y_{big} = y b i g | k)`.

Source: Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq
model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047. -/
theorem dataLaw_real_singleton (y : (b : Fin B) → Fin (n b) → Fin G → ℕ) :
    P.dataLaw.real {fun c => y c.1 c.2} = P.likelihood y := by
  rw [measureReal_def, dataLaw, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod,
    likelihood, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def, cellLaw_real_singleton]

/-- **The likelihood is positive.** For BUSseq parameters and every observed count array `y`, the
observed-data likelihood `L_o(Θ | y)` is positive: every count has positive probability given
every cell type, and some cell type of each batch has positive probability. -/
theorem likelihood_pos (y : (b : Fin B) → Fin (n b) → Fin G → ℕ) : 0 < P.likelihood y := by
  refine Finset.prod_pos fun b _ => Finset.prod_pos fun i _ => ?_
  obtain ⟨k, hk⟩ : ∃ k, 0 < P.π b k := by
    by_contra h
    push Not at h
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
    rw [P.sum_π b, Finset.sum_const_zero] at this
    linarith
  refine Finset.sum_pos' (fun k _ => mul_nonneg (P.π_nonneg b k)
    (Finset.prod_nonneg fun g _ => (observedMass_pos (P.φ_pos b g) (P.mean_pos b i g k) _ _ _).le))
    ⟨k, Finset.mem_univ k, mul_pos hk (Finset.prod_pos fun g _ =>
      observedMass_pos (P.φ_pos b g) (P.mean_pos b i g k) _ _ _)⟩

end Params

end Domains.Biology.Omics.BUSseq
