/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import CSLibExt.MachineLearning.Classification.LogisticSVM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A logistic boosting step with additive and genotype-specific variant scores

GenoBoost builds a polygenic score for a binary disease by logistic boosting over genetic
variants. Individuals `i` have disease status `yᵢ ∈ {+1, -1}` and, at each candidate variant,
a genotype `G(xᵢ) ∈ {0, 1, 2}`; `F` is the current log-odds score. Each step computes the
probabilities `pᵢ = σ(F(xᵢ))`, the working responses `zᵢ` (`workingResponse`) and the weights
`wᵢ = pᵢ (1 - pᵢ)` (`workingWeight`), and for each variant the class sums
`W_k = ∑_{G(xᵢ) = k} wᵢ` (`classWeight`) and `U_k = ∑_{G(xᵢ) = k} wᵢ zᵢ` (`classResponse`).

* `zᵢ` and `wᵢ` are the Newton quantities of the negative log-likelihood of logistic regression
  (`Cslib.MachineLearning.LogisticSVM.logisticNLL`) in the log-odds `F(xᵢ)`: with the labels
  `y*ᵢ = (1 + yᵢ) / 2 ∈ {0, 1}`, its derivative in `F(xᵢ)` is `pᵢ - y*ᵢ`, the derivative of
  that is `wᵢ`, and `zᵢ = (y*ᵢ - pᵢ) / wᵢ`.
* The weighted squared loss `∑ᵢ wᵢ (f(xᵢ) - zᵢ)²` of a score that depends on the genotype only
  is `∑_k (W_k a_k² - 2 U_k a_k) + ∑ᵢ wᵢ zᵢ²`, where `a_k` is the score of class `k`
  (`sum_mul_sq_sub_eq`).
* For additive scores `c + α G(x)`, the intercept `additiveIntercept W U` and the slope
  `additiveSlope W U` give the unique minimizer when `W₀ W₁ + W₁ W₂ + 4 W₀ W₂ > 0`
  (`additive_isMinimizer`), that is when at least two classes have positive weight.
* For genotype-specific scores `s_{G(x)}`, the class means `s_k = U_k / W_k` give a minimizer,
  the unique one when every class has positive weight (`genotypeSpecific_isMinimizer`).
* The step selects the variant whose fitted score has the smallest loss and updates the score
  to `F + γ f` (`boostUpdate`). `genoBoost_step` states the whole step for the working
  quantities of a sample.

## Main definitions

* `workingResponse`, `workingWeight`: the working response and the weight of an individual.
* `classWeight`, `classResponse`: the genotype-class sums.
* `additiveIntercept`, `additiveSlope`: the additive score's intercept and slope.
* `boostUpdate`: the boosting update.

## Main results

* `sum_mul_sq_sub_eq`: the loss of a genotype-coded score in terms of the class sums.
* `additive_isMinimizer`: the additive intercept and slope minimize the loss.
* `genotypeSpecific_isMinimizer`: the class means minimize the loss.
* `genoBoost_step`: the boosting step, from the working quantities of a sample.

## Implementation notes

The definitions take arbitrary real inputs. `workingResponse y F` is `1 / σ(F)` for `y = 1` and
`-1 / (1 - σ(F))` for any other `y`; the class sums take any weights and genotypes; the intercept
and the slope are their formulas in any reals `W_k`, `U_k`, read with `x / 0 = 0`; `boostUpdate`
takes any learning rate. Ohta, Tanigawa, Suzuki, Kellis and Morishita define the working
response for disease status `yᵢ ∈ {+1, -1}` and `p_{t,i} = 1 / (1 + exp(-F_t(xᵢ)))`, the class
sums for the sample weights and the genotypes at a variant, and the update for a learning rate
`0 < γ ≤ 1` (Methods, "Overview of the GenoBoost algorithm", Algorithm 1, Eqs (1)–(7)). They
give the intercept and the slope as "the parameters for the optimal GenoBoost scores under the
additive model" and set the class means for the non-additive model, which they call "the provably
optimal genotype-dependent scores" (Results, "Overview of the GenoBoost study"); they refer to
their Supplementary Methods, Theorems 1–7, for the proofs of optimality, which were not read. The
conditions under which these minimize the loss, the uniqueness, the consequence of the selection,
the Newton reading of the working quantities and the proofs of this module are derived here.

`MathlibExt.Probability.Statistics.GLM.IRLS.workingResponse` is the working response
`η + (y - μ) / w` of iteratively reweighted least squares for a generalized linear model. For the
logistic model with labels `y* = (1 + y) / 2` and `y ∈ {1, -1}`, it exceeds `workingResponse y η`
by the linear predictor `η`, as a test checks.

## References

* R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score method boosted
  by non-additive models*, Nature Communications 15 (2024) 4433 (the published version, read on
  PubMed Central, PMC11522481): Methods, "Overview of the GenoBoost algorithm", Algorithm 1,
  Eqs (1)–(7).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.GenoBoost

open Finset Real

/-! ### Working quantities and class sums -/

/-- **Working response of a logistic boosting step.** For real numbers $y$ and $F$,

`workingResponse y F` is $1 / \sigma(F)$ if $y = 1$, and $-1 / (1 - \sigma(F))$ otherwise,

where $\sigma(F) = 1 / (1 + \exp(-F))$.

Source: introduced here, for the sample working response $z_{t,i}$ of R. Ohta, Y. Tanigawa,
Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive
models*, Nature Communications 15 (2024) 4433 (the published version, read on PubMed Central,
PMC11522481), Methods, Algorithm 1, Eq. (1), which is stated there for the disease status
$y_i \in \{+1, -1\}$ of individual $i$ and $F = F_t(x_i)$. -/
noncomputable def workingResponse (y F : ℝ) : ℝ :=
  if y = 1 then 1 / sigmoid F else -1 / (1 - sigmoid F)

/-- **Weight of a logistic boosting step.** For a real number $F$,

`workingWeight F` is $\sigma(F)\,(1 - \sigma(F))$, where $\sigma(F) = 1 / (1 + \exp(-F))$.

Source: R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score
method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published
version, read on PubMed Central, PMC11522481), Methods, Algorithm 1, Eq. (1), the sample
weight $w_{t,i}$ with $F = F_t(x_i)$. -/
noncomputable def workingWeight (F : ℝ) : ℝ :=
  sigmoid F * (1 - sigmoid F)

variable {ι : Type*} [Fintype ι]

/-- **Weight of a genotype class.** For functions `w : ι → ℝ` and `g : ι → Fin 3` on a
finite type `ι`, and `k : Fin 3`,

`classWeight w g k` is $\sum_{i \,:\, g(i) = k} w_i$.

Source: introduced here, for the class sum $W_{t,k}$ of R. Ohta, Y. Tanigawa, Y. Suzuki,
M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature
Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481),
Methods, Algorithm 1, step 1, which is stated there for the sample weights $w_{t,i}$ and the
genotypes $G_t(x_i) \in \{0, 1, 2\}$ of the individuals at a variant. -/
noncomputable def classWeight (w : ι → ℝ) (g : ι → Fin 3) (k : Fin 3) : ℝ :=
  ∑ i with g i = k, w i

/-- **Weighted response of a genotype class.** For functions `w z : ι → ℝ` and
`g : ι → Fin 3` on a finite type `ι`, and `k : Fin 3`,

`classResponse w z g k` is $\sum_{i \,:\, g(i) = k} w_i z_i$.

Source: introduced here, for the class sum $U_{t,k}$ of R. Ohta, Y. Tanigawa, Y. Suzuki,
M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature
Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481),
Methods, Algorithm 1, step 1, which is stated there for the sample weights $w_{t,i}$, the
working responses $z_{t,i}$ and the genotypes $G_t(x_i) \in \{0, 1, 2\}$ of the individuals
at a variant. -/
noncomputable def classResponse (w z : ι → ℝ) (g : ι → Fin 3) (k : Fin 3) : ℝ :=
  ∑ i with g i = k, w i * z i

/-! ### The additive score -/

/-- **Intercept of the additive variant score.** For real numbers $W_k$ (`W k`) and $U_k$
(`U k`), $k = 0, 1, 2$, `additiveIntercept W U` is

$$\frac{(W_1 + 4 W_2) U_0 + 2 W_2 U_1 - W_1 U_2}{W_0 W_1 + W_1 W_2 + 4 W_0 W_2},$$

with $x / 0 = 0$.

Source: introduced here, for the intercept $c_t$ of R. Ohta, Y. Tanigawa, Y. Suzuki,
M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature
Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481),
Methods, Algorithm 1, Eq. (2), which is stated there for the class sums $W_{t,k}$ and
$U_{t,k}$ of a variant. -/
noncomputable def additiveIntercept (W U : Fin 3 → ℝ) : ℝ :=
  ((W 1 + 4 * W 2) * U 0 + 2 * W 2 * U 1 - W 1 * U 2) /
    (W 0 * W 1 + W 1 * W 2 + 4 * W 0 * W 2)

/-- **Slope of the additive variant score.** For real numbers $W_k$ (`W k`) and $U_k$
(`U k`), $k = 0, 1, 2$, `additiveSlope W U` is

$$\frac{-(W_1 + 2 W_2) U_0 + (W_0 - W_2) U_1 + (2 W_0 + W_1) U_2}
  {W_0 W_1 + W_1 W_2 + 4 W_0 W_2},$$

with $x / 0 = 0$.

Source: introduced here, for the slope $\alpha_t$ of R. Ohta, Y. Tanigawa, Y. Suzuki,
M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature
Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481),
Methods, Algorithm 1, Eq. (3), which is stated there for the class sums $W_{t,k}$ and
$U_{t,k}$ of a variant. -/
noncomputable def additiveSlope (W U : Fin 3 → ℝ) : ℝ :=
  (-(W 1 + 2 * W 2) * U 0 + (W 0 - W 2) * U 1 + (2 * W 0 + W 1) * U 2) /
    (W 0 * W 1 + W 1 * W 2 + 4 * W 0 * W 2)

/-! ### The boosting update -/

/-- **Boosting update.** For functions `F f : X → ℝ` and a real number $\gamma$,

`boostUpdate F γ f x` is $F(x) + \gamma f(x)$.

Source: introduced here, for the update $F_{t+1} = F_t + \gamma f_t$, Eq. (7), of R. Ohta,
Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score method boosted by
non-additive models*, Nature Communications 15 (2024) 4433 (the published version, read on
PubMed Central, PMC11522481), Methods, Algorithm 1, step 4, which is stated there for a
learning rate $0 < \gamma \le 1$ and the score $f_t$ of the selected variant. -/
noncomputable def boostUpdate {X : Type*} (F : X → ℝ) (γ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  F x + γ * f x

/-! ### The loss in terms of the class sums -/

/-- **The loss of a genotype-coded score in terms of the class sums.** For
weights `w`, responses `z`, genotypes `g : ι → Fin 3` and scores `a : Fin 3 → ℝ` of the classes,

$$\sum_i w_i \big(a_{g(i)} - z_i\big)^2 = \sum_{k} \big(W_k a_k^2 - 2 U_k a_k\big)
  + \sum_i w_i z_i^2,$$

with $W$ = `classWeight w g` and $U$ = `classResponse w z g`.

Source: derived here, by expanding the squares and summing over the genotype classes. -/
theorem sum_mul_sq_sub_eq (w z : ι → ℝ) (g : ι → Fin 3) (a : Fin 3 → ℝ) :
    ∑ i, w i * (a (g i) - z i) ^ 2 =
      ∑ k, (classWeight w g k * a k ^ 2 - 2 * classResponse w z g k * a k) +
        ∑ i, w i * z i ^ 2 := by
  have hsplit : ∀ i, w i * (a (g i) - z i) ^ 2 =
      (w i * a (g i) ^ 2 - 2 * (w i * z i) * a (g i)) + w i * z i ^ 2 := fun i => by ring
  simp_rw [hsplit, sum_add_distrib]
  congr 1
  rw [← Finset.sum_fiberwise (s := univ) (g := g)]
  refine sum_congr rfl fun k _ => ?_
  rw [classWeight, classResponse, sum_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]

/-! ### The optimal scores -/

-- The class weights are nonnegative for nonnegative weights.
private theorem classWeight_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (g : ι → Fin 3) (k : Fin 3) :
    0 ≤ classWeight w g k :=
  sum_nonneg fun i _ => hw i

-- A class with zero weight has zero weighted response, for nonnegative weights.
private theorem classResponse_eq_zero {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (z : ι → ℝ)
    (g : ι → Fin 3) {k : Fin 3} (hk : classWeight w g k = 0) : classResponse w z g k = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 hk
  exact sum_eq_zero fun i hi => by rw [h i hi, zero_mul]

/-- **Optimal additive variant score.** Let `w` be nonnegative weights, `z` responses and
`g : ι → Fin 3` genotypes, with class sums $W$ = `classWeight w g` and
$U$ = `classResponse w z g` such that $W_0 W_1 + W_1 W_2 + 4 W_0 W_2 > 0$. Then
$c^{\ast}$ = `additiveIntercept W U` and $\alpha^{\ast}$ = `additiveSlope W U` minimize
the loss of the additive scores: for all real $c$ and $\alpha$,

$$\sum_i w_i \big(c^{\ast} + \alpha^{\ast} g(i) - z_i\big)^2
  \le \sum_i w_i \big(c + \alpha g(i) - z_i\big)^2,$$

with equality only for $c = c^{\ast}$ and $\alpha = \alpha^{\ast}$.

Source: R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score
method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published
version, read on PubMed Central, PMC11522481), Methods, "Overview of the GenoBoost
algorithm", Algorithm 1, Eqs (2) and (3), give $c^{\ast}$ and $\alpha^{\ast}$ as the
parameters of the optimal additive scores, for the sample weights and working responses of a
logistic boosting step, and refer to their Supplementary Methods, Theorems 1–7, for the proof
of optimality, which was not read. The condition on the class sums, the uniqueness and this
proof are derived here: the pair $(c^{\ast}, \alpha^{\ast})$ solves the normal equations
$c \sum_k W_k + \alpha \sum_k k W_k = \sum_k U_k$,
$c \sum_k k W_k + \alpha \sum_k k^2 W_k = \sum_k k U_k$, so the loss of $(c, \alpha)$
exceeds that of $(c^{\ast}, \alpha^{\ast})$ by
$\sum_k W_k \big((c - c^{\ast}) + k (\alpha - \alpha^{\ast})\big)^2$. -/
theorem additive_isMinimizer {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (z : ι → ℝ) (g : ι → Fin 3)
    (hD : 0 < classWeight w g 0 * classWeight w g 1 + classWeight w g 1 * classWeight w g 2 +
      4 * classWeight w g 0 * classWeight w g 2) (c α : ℝ) :
    ∑ i, w i * (additiveIntercept (classWeight w g) (classResponse w z g) +
        additiveSlope (classWeight w g) (classResponse w z g) * (g i : ℕ) - z i) ^ 2 ≤
      ∑ i, w i * (c + α * (g i : ℕ) - z i) ^ 2 ∧
    (∑ i, w i * (c + α * (g i : ℕ) - z i) ^ 2 =
        ∑ i, w i * (additiveIntercept (classWeight w g) (classResponse w z g) +
          additiveSlope (classWeight w g) (classResponse w z g) * (g i : ℕ) - z i) ^ 2 →
      c = additiveIntercept (classWeight w g) (classResponse w z g) ∧
        α = additiveSlope (classWeight w g) (classResponse w z g)) := by
  -- The loss of an additive score through the class sums.
  have hloss (c' α' : ℝ) : ∑ i, w i * (c' + α' * (g i : ℕ) - z i) ^ 2 =
      (classWeight w g 0 * c' ^ 2 - 2 * classResponse w z g 0 * c') +
        (classWeight w g 1 * (c' + α') ^ 2 - 2 * classResponse w z g 1 * (c' + α')) +
        (classWeight w g 2 * (c' + 2 * α') ^ 2 - 2 * classResponse w z g 2 * (c' + 2 * α')) +
        ∑ i, w i * z i ^ 2 := by
    rw [sum_mul_sq_sub_eq w z g (fun k => c' + α' * (k : ℕ)), Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have hW0 := classWeight_nonneg hw g 0
  have hW1 := classWeight_nonneg hw g 1
  have hW2 := classWeight_nonneg hw g 2
  set W := classWeight w g with hW
  set U := classResponse w z g with hU
  set c₀ := additiveIntercept W U with hc₀
  set α₀ := additiveSlope W U with hα₀
  have hinv : (W 0 * W 1 + W 1 * W 2 + 4 * W 0 * W 2) *
      (W 0 * W 1 + W 1 * W 2 + 4 * W 0 * W 2)⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
  -- The normal equations.
  have hN1 : W 0 * c₀ + W 1 * (c₀ + α₀) + W 2 * (c₀ + 2 * α₀) = U 0 + U 1 + U 2 := by
    rw [hc₀, hα₀, additiveIntercept, additiveSlope, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (U 0 + U 1 + U 2) * hinv
  have hN2 : W 1 * (c₀ + α₀) + 2 * (W 2 * (c₀ + 2 * α₀)) = U 1 + 2 * U 2 := by
    rw [hc₀, hα₀, additiveIntercept, additiveSlope, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (U 1 + 2 * U 2) * hinv
  have hgap (c' α' : ℝ) : ∑ i, w i * (c' + α' * (g i : ℕ) - z i) ^ 2 =
      ∑ i, w i * (c₀ + α₀ * (g i : ℕ) - z i) ^ 2 + (W 0 * (c' - c₀) ^ 2 +
        W 1 * ((c' - c₀) + (α' - α₀)) ^ 2 + W 2 * ((c' - c₀) + 2 * (α' - α₀)) ^ 2) := by
    rw [hloss c' α', hloss c₀ α₀]
    linear_combination (2 * (c' - c₀)) * hN1 + (2 * (α' - α₀)) * hN2
  have t0 := mul_nonneg hW0 (sq_nonneg (c - c₀))
  have t1 := mul_nonneg hW1 (sq_nonneg ((c - c₀) + (α - α₀)))
  have t2 := mul_nonneg hW2 (sq_nonneg ((c - c₀) + 2 * (α - α₀)))
  refine ⟨by rw [hgap c α]; linarith, fun heq => ?_⟩
  rw [hgap c α, add_eq_left] at heq
  -- Each of the three nonnegative terms vanishes.
  have h0 : W 0 = 0 ∨ c - c₀ = 0 := by
    rcases mul_eq_zero.1 (show W 0 * (c - c₀) ^ 2 = 0 by linarith) with h | h
    exacts [Or.inl h, Or.inr (pow_eq_zero_iff two_ne_zero |>.1 h)]
  have h1 : W 1 = 0 ∨ (c - c₀) + (α - α₀) = 0 := by
    rcases mul_eq_zero.1 (show W 1 * ((c - c₀) + (α - α₀)) ^ 2 = 0 by linarith) with h | h
    exacts [Or.inl h, Or.inr (pow_eq_zero_iff two_ne_zero |>.1 h)]
  have h2 : W 2 = 0 ∨ (c - c₀) + 2 * (α - α₀) = 0 := by
    rcases mul_eq_zero.1 (show W 2 * ((c - c₀) + 2 * (α - α₀)) ^ 2 = 0 by linarith) with h | h
    exacts [Or.inl h, Or.inr (pow_eq_zero_iff two_ne_zero |>.1 h)]
  -- At least two classes have positive weight, which pins down both parameters.
  have key : c - c₀ = 0 ∧ α - α₀ = 0 := by
    rcases h0 with h0 | h0
    · have h12 : 0 < W 1 * W 2 := by rw [h0] at hD; simpa using hD
      have h1' := h1.resolve_left fun h => by rw [h] at h12; simp at h12
      have h2' := h2.resolve_left fun h => by rw [h] at h12; simp at h12
      constructor <;> linarith
    · rcases h1 with h1 | h1
      · have h02 : 0 < W 0 * W 2 := by rw [h1] at hD; nlinarith
        have h2' := h2.resolve_left fun h => by rw [h] at h02; simp at h02
        constructor <;> linarith
      · constructor <;> linarith
  exact ⟨by linarith [key.1], by linarith [key.2]⟩

/-- **Optimal genotype-specific variant score.** Let `w` be nonnegative weights, `z`
responses and `g : ι → Fin 3` genotypes, with class sums $W$ = `classWeight w g` and
$U$ = `classResponse w z g`. Then the class means $s^{\ast}_k = U_k / W_k$, read with
$x / 0 = 0$, minimize the loss of the genotype-specific scores: for every `s : Fin 3 → ℝ`,

$$\sum_i w_i \big(s^{\ast}_{g(i)} - z_i\big)^2 \le \sum_i w_i \big(s_{g(i)} - z_i\big)^2,$$

and if every class has positive weight, equality holds only for $s = s^{\ast}$.

Source: R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score
method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published
version, read on PubMed Central, PMC11522481), Methods, "Overview of the GenoBoost
algorithm", Algorithm 1, Eq. (4), set $s^{\ast}_k = U_k / W_k$ for the non-additive model,
for the sample weights and working responses of a logistic boosting step; Results, "Overview
of the GenoBoost study", call these "the provably optimal genotype-dependent scores", with the
proof in their Supplementary Methods, Theorems 1–7, which was not read. The convention for an
empty class, the condition for uniqueness and this proof are derived here: by
`sum_mul_sq_sub_eq`, the loss of $s$ exceeds that of $s^{\ast}$ by
$\sum_k W_k (s_k - s^{\ast}_k)^2$, and a class of weight $0$ has $U_k = 0$ and does not
enter the loss. -/
theorem genotypeSpecific_isMinimizer {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (z : ι → ℝ)
    (g : ι → Fin 3) (s : Fin 3 → ℝ) :
    ∑ i, w i * (classResponse w z g (g i) / classWeight w g (g i) - z i) ^ 2 ≤
      ∑ i, w i * (s (g i) - z i) ^ 2 ∧
    ((∀ k, 0 < classWeight w g k) →
      ∑ i, w i * (s (g i) - z i) ^ 2 =
        ∑ i, w i * (classResponse w z g (g i) / classWeight w g (g i) - z i) ^ 2 →
      s = fun k => classResponse w z g k / classWeight w g k) := by
  have hgap : ∑ i, w i * (s (g i) - z i) ^ 2 =
      ∑ i, w i * (classResponse w z g (g i) / classWeight w g (g i) - z i) ^ 2 +
        ∑ k, classWeight w g k * (s k - classResponse w z g k / classWeight w g k) ^ 2 := by
    rw [sum_mul_sq_sub_eq w z g s,
      sum_mul_sq_sub_eq w z g (fun k => classResponse w z g k / classWeight w g k)]
    -- The gap of each class at its mean.
    have hk (k : Fin 3) : classWeight w g k * s k ^ 2 - 2 * classResponse w z g k * s k =
        (classWeight w g k * (classResponse w z g k / classWeight w g k) ^ 2 -
          2 * classResponse w z g k * (classResponse w z g k / classWeight w g k)) +
        classWeight w g k * (s k - classResponse w z g k / classWeight w g k) ^ 2 := by
      by_cases hW : classWeight w g k = 0
      · simp [hW, classResponse_eq_zero hw z g hW]
      · field_simp
        ring
    simp_rw [hk, sum_add_distrib]
    ring
  have hnn : 0 ≤ ∑ k, classWeight w g k * (s k - classResponse w z g k / classWeight w g k) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (classWeight_nonneg hw g k) (sq_nonneg _)
  refine ⟨by rw [hgap]; linarith, fun hpos heq => ?_⟩
  rw [hgap, add_eq_left] at heq
  have hk := (sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (classWeight_nonneg hw g k) (sq_nonneg _)).1 heq
  funext k
  have := hk k (mem_univ k)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hpos k).ne'
  · linarith [pow_eq_zero_iff two_ne_zero |>.1 h]

/-! ### The boosting step -/

-- The working weights are positive.
private theorem workingWeight_pos (F : ℝ) : 0 < workingWeight F :=
  mul_pos (sigmoid_pos F) (sub_pos.2 (sigmoid_lt_one F))

-- The class of an individual weighs at least as much as the individual.
private theorem le_classWeight {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (g : ι → Fin 3) (i : ι) :
    w i ≤ classWeight w g (g i) :=
  single_le_sum (f := w) (fun j _ => hw j) (mem_filter.2 ⟨mem_univ i, rfl⟩)

-- Two classes of positive weight make `W₀ W₁ + W₁ W₂ + 4 W₀ W₂` positive.
private theorem det_pos {W : Fin 3 → ℝ} (hW : ∀ k, 0 ≤ W k) {a b : Fin 3} (hab : a ≠ b)
    (ha : 0 < W a) (hb : 0 < W b) : 0 < W 0 * W 1 + W 1 * W 2 + 4 * W 0 * W 2 := by
  have h0 := hW 0
  have h1 := hW 1
  have h2 := hW 2
  fin_cases a <;> fin_cases b <;> simp at hab ha hb ⊢ <;>
    nlinarith [mul_pos ha hb, mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]

/-- **A logistic boosting step with additive and genotype-specific variant scores.** Let
individuals `i : Fin N` have inputs $x_i$ (`xs i`) in a set `X`, disease status
$y_i \in \{1, -1\}$ and log-odds $F(x_i)$, and let each variant $v$ of a set `V` have
genotypes $G_v$ (`G v : X → Fin 3`). Write $\theta_i = F(x_i)$,
$y^{\ast}_i = (1 + y_i) / 2$ (`ystar i`), $w_i$ = `workingWeight (θ i)`,
$z_i$ = `workingResponse (y i) (θ i)`, $W_v$ = `classWeight w (G v ∘ xs)` and
$U_v$ = `classResponse w z (G v ∘ xs)`, and, for `f : X → ℝ`,
$L(f) = \sum_i w_i (f(x_i) - z_i)^2$. Let $f_v(x) = c_v + \alpha_v G_v(x)$ with
$c_v$ = `additiveIntercept (W v) (U v)` and $\alpha_v$ = `additiveSlope (W v) (U v)`, and
$g_v(x) = U_v(G_v(x)) / W_v(G_v(x))$. Then:

1. for each $i$, the negative log-likelihood $\ell$ = `logisticNLL 1 ystar` of logistic
   regression, as a function of the log-odds $\theta$, has along coordinate $i$ the
   derivative $\sigma(s) - y^{\ast}_i$ at every $s$; this derivative has derivative $w_i$
   at $\theta_i$; and $z_i = (y^{\ast}_i - \sigma(\theta_i)) / w_i$;
2. if two individuals have different genotypes at $v$, then
   $L(f_v) \le L(x \mapsto c + \alpha G_v(x))$ for all real $c$ and $\alpha$, with equality
   only for $c = c_v$ and $\alpha = \alpha_v$;
3. $L(g_v) \le L(x \mapsto s(G_v(x)))$ for all `s : Fin 3 → ℝ`, and if every genotype
   occurs at $v$, equality holds only for $s(k) = U_v(k) / W_v(k)$ for every $k$;
4. if every variant has two individuals with different genotypes and $v$ minimizes
   $v' \mapsto L(f_{v'})$, then $L(f_v) \le L(x \mapsto c + \alpha G_{v'}(x))$ for every
   variant $v'$ and all $c$, $\alpha$; and if $v$ minimizes $v' \mapsto L(g_{v'})$, then
   $L(g_v) \le L(x \mapsto s(G_{v'}(x)))$ for every $v'$ and $s$.

Source: R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score
method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published
version, read on PubMed Central, PMC11522481), Methods, "Overview of the GenoBoost
algorithm", Algorithm 1, Eqs (1)–(7), give $w_i$, $z_i$, the class sums, $c_v$ and
$\alpha_v$ as the parameters of the optimal additive scores, $U_v(k) / W_v(k)$ as the scores
of the non-additive model, and the selection of the variant whose score has the smallest loss
before the update $F + \gamma f$ (`boostUpdate`) with $0 < \gamma \le 1$; Results, "Overview
of the GenoBoost study", call the scores $U_v(k) / W_v(k)$ "the provably optimal
genotype-dependent scores". They refer to their Supplementary Methods, Theorems 1–7, for the
proofs of optimality, which were not read. Clause 1, the conditions and the uniqueness in
clauses 2 and 3, clause 4 and these proofs are derived here. -/
theorem genoBoost_step {X V : Type*} {N : ℕ} (xs : Fin N → X) (y : Fin N → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (F : X → ℝ) (G : V → X → Fin 3) :
    let θ : Fin N → ℝ := fun i => F (xs i)
    let ystar : Fin N → ℝ := fun i => (1 + y i) / 2
    let w : Fin N → ℝ := fun i => workingWeight (θ i)
    let z : Fin N → ℝ := fun i => workingResponse (y i) (θ i)
    let W : V → Fin 3 → ℝ := fun v => classWeight w fun i => G v (xs i)
    let U : V → Fin 3 → ℝ := fun v => classResponse w z fun i => G v (xs i)
    let L : (X → ℝ) → ℝ := fun f => ∑ i, w i * (f (xs i) - z i) ^ 2
    let fAdd : V → X → ℝ := fun v x =>
      additiveIntercept (W v) (U v) + additiveSlope (W v) (U v) * (G v x : ℕ)
    let fGen : V → X → ℝ := fun v x => U v (G v x) / W v (G v x)
    (∀ i, (∀ s, HasDerivAt
        (fun r => Cslib.MachineLearning.LogisticSVM.logisticNLL (1 : Matrix (Fin N) (Fin N) ℝ)
          ystar (Function.update θ i r)) (sigmoid s - ystar i) s) ∧
      HasDerivAt (fun s => sigmoid s - ystar i) (w i) (θ i) ∧
      z i = (ystar i - sigmoid (θ i)) / w i) ∧
    (∀ v, (∃ i j, G v (xs i) ≠ G v (xs j)) → ∀ c α : ℝ,
      L (fAdd v) ≤ L (fun x => c + α * (G v x : ℕ)) ∧
      (L (fun x => c + α * (G v x : ℕ)) = L (fAdd v) →
        c = additiveIntercept (W v) (U v) ∧ α = additiveSlope (W v) (U v))) ∧
    (∀ v (s : Fin 3 → ℝ), L (fGen v) ≤ L (fun x => s (G v x)) ∧
      ((∀ k, ∃ i, G v (xs i) = k) → L (fun x => s (G v x)) = L (fGen v) →
        ∀ k, s k = U v k / W v k)) ∧
    (∀ v, (∀ v', ∃ i j, G v' (xs i) ≠ G v' (xs j)) → (∀ v', L (fAdd v) ≤ L (fAdd v')) →
      ∀ v' (c α : ℝ), L (fAdd v) ≤ L (fun x => c + α * (G v' x : ℕ))) ∧
    (∀ v, (∀ v', L (fGen v) ≤ L (fGen v')) →
      ∀ v' (s : Fin 3 → ℝ), L (fGen v) ≤ L (fun x => s (G v' x))) := by
  intro θ ystar w z W U L fAdd fGen
  have hw : ∀ i, 0 ≤ w i := fun i => (workingWeight_pos (θ i)).le
  -- The additive and genotype-specific minimizer properties at one variant.
  have hadd (v : V) (h2 : ∃ i j, G v (xs i) ≠ G v (xs j)) (c α : ℝ) :
      L (fAdd v) ≤ L (fun x => c + α * (G v x : ℕ)) ∧
      (L (fun x => c + α * (G v x : ℕ)) = L (fAdd v) →
        c = additiveIntercept (W v) (U v) ∧ α = additiveSlope (W v) (U v)) := by
    obtain ⟨i, j, hij⟩ := h2
    have hD := det_pos (W := W v) (fun k => classWeight_nonneg hw _ k) hij
      ((workingWeight_pos (θ i)).trans_le (le_classWeight hw (fun i => G v (xs i)) i))
      ((workingWeight_pos (θ j)).trans_le (le_classWeight hw (fun i => G v (xs i)) j))
    exact additive_isMinimizer hw z (fun i => G v (xs i)) hD c α
  have hgen (v : V) (s : Fin 3 → ℝ) : L (fGen v) ≤ L (fun x => s (G v x)) ∧
      ((∀ k, ∃ i, G v (xs i) = k) → L (fun x => s (G v x)) = L (fGen v) →
        ∀ k, s k = U v k / W v k) := by
    obtain ⟨hle, huniq⟩ := genotypeSpecific_isMinimizer hw z (fun i => G v (xs i)) s
    refine ⟨hle, fun hall heq k => ?_⟩
    have hpos : ∀ k, 0 < W v k := fun k => by
      obtain ⟨i, hi⟩ := hall k
      have := (workingWeight_pos (θ i)).trans_le (le_classWeight hw (fun i => G v (xs i)) i)
      simpa [hi] using this
    exact congrFun (huniq hpos heq) k
  refine ⟨fun i => ⟨fun s => ?_, ?_, ?_⟩, hadd, hgen, fun v h2 hmin v' c α =>
    (hmin v').trans (hadd v' (h2 v') c α).1, fun v hmin v' s => (hmin v').trans (hgen v' s).1⟩
  · -- The derivative of the negative log-likelihood along coordinate `i`.
    have hfun : (fun r => Cslib.MachineLearning.LogisticSVM.logisticNLL
        (1 : Matrix (Fin N) (Fin N) ℝ) ystar (Function.update θ i r)) =
        fun r => (Real.log (1 + Real.exp r) - ystar i * r) +
          ∑ k ∈ ({i}ᶜ : Finset (Fin N)), (Real.log (1 + Real.exp (θ k)) - ystar k * θ k) := by
      funext r
      rw [Cslib.MachineLearning.LogisticSVM.logisticNLL, Matrix.one_mulVec,
        Fintype.sum_eq_add_sum_compl i, Function.update_self]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (by simpa using hk)]
    rw [hfun]
    exact (((Cslib.MachineLearning.LogisticSVM.hasDerivAt_log_one_add_exp s).sub
      ((hasDerivAt_id s).const_mul (ystar i))).add_const _).congr_deriv (by simp)
  · exact (hasDerivAt_sigmoid (θ i)).sub_const _
  · -- The working response is the Newton step `-(σ(θᵢ) - y*ᵢ) / wᵢ`.
    have hσ0 : sigmoid (θ i) ≠ 0 := (sigmoid_pos _).ne'
    have hσ1 : 1 - sigmoid (θ i) ≠ 0 := (sub_pos.2 (sigmoid_lt_one _)).ne'
    rcases hy i with h | h
    · simp only [z, w, ystar, workingResponse, workingWeight, h, ↓reduceIte]
      field_simp
      ring
    · simp only [z, w, ystar, workingResponse, workingWeight, h]
      rw [ite_eq_right (by norm_num)]
      field_simp
      ring

end Domains.Biology.StatisticalGenetics.GenoBoost
