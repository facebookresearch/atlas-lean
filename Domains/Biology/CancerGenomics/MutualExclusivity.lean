/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IsLUB

/-!
# Generative mutual exclusivity model and test

Szczurek and Beerenwinkel model a binary alteration matrix with `N` rows (patients) and `n`
columns (the genes of a candidate pattern) by a generative process with four parameters: the
coverage `γ`, the impurity `δ`, the false positive rate `α` and the false negative rate `β`.
Independently for each patient, a hidden coverage indicator `C` equals `1` with probability `γ`;
a hidden gene `X` is uniform among the `n` genes; the true alteration status `T g` of gene `g` is
`1` for `g = X` when `C = 1` (the exclusive alteration), `1` with probability `δ` for `g ≠ X`
when `C = 1` (an impure alteration), and `0` when `C = 0`; and the observed status `Y g` equals
`T g` except for false positives (probability `α`) and false negatives (probability `β`),
independently across genes.

## Main results

* `rowLikelihood_eq_rowCountLikelihood`: the probability of an observed row `y`, obtained by
  summing the complete-data likelihood over the hidden `C`, `X` and `T`, depends only on the
  number `k` of ones in `y`, and equals
  `pₖ = (1 - γ) αᵏ (1 - α)ⁿ⁻ᵏ + (γ / n) (k (1 - β) dᵏ⁻¹ (1 - d)ⁿ⁻ᵏ + (n - k) β dᵏ (1 - d)ⁿ⁻ᵏ⁻¹)`
  with `d = δ (1 - β) + (1 - δ) α`.
* `sum_completeLikelihood`, `sum_rowLikelihood`, `sum_choose_mul_rowCountLikelihood`: the
  model is a probability distribution, `∑ₖ C(n, k) pₖ = 1`.
* `rowCountLikelihood_errorFree_zero`, `rowCountLikelihood_errorFree`: for `α = β = 0`,
  `p₀ = 1 - γ` and `pₖ = γ (k / n) δᵏ⁻¹ (1 - δ)ⁿ⁻ᵏ` for `k ≥ 1`.
* `dataLikelihood_eq_countLikelihood`: the likelihood of a data matrix is `∏ₖ pₖ ^ cₖ`, where
  `cₖ` is the number of rows with exactly `k` ones.
* `logLikelihood_errorFree`: the error-free log-likelihood, equation (3) of the source.
* `errorFree_mle`, `errorFree_mle_logLikelihood`: the closed-form maximum likelihood estimates
  `γ̂ = (∑_{k ≥ 1} cₖ) / N` and `δ̂ = (∑_{k ≥ 1} (k - 1) cₖ) / ((n - 1) ∑_{k ≥ 1} cₖ)` of the
  error-free model, for `n ≥ 2`, at least one nonempty row and `δ̂ < 1`.
* `errorFree_supremum_not_attained`: when every nonempty row consists of ones only, `δ̂ = 1` and
  the supremum of the likelihood over `γ ∈ [0, 1]`, `δ ∈ [0, 1)` is not attained.
* `indep_mle`: the independence model's estimates `q̂ g = N_g / N`.
* `vuongStatistic`, `meTestStatistic_eq`, `vuongStatistic_pos_iff`: Vuong's statistic for the
  comparison of the two models.

## References

* E. Szczurek and N. Beerenwinkel, *Modeling mutual exclusivity of cancer mutations*, PLoS
  Computational Biology 10 (2014), e1003503, <https://doi.org/10.1371/journal.pcbi.1003503>:
  Results ("Modeling and testing for mutual exclusivity", Proposition 1), Materials and Methods
  ("Generative mutual exclusivity model", equations (1)–(2); "Parameter estimation in the model
  without errors", equation (3); "Independence model", equation (4); "Testing for mutual
  exclusivity", equation (5)), and Text S1 ("Likelihood in the mutual exclusivity model",
  equations (1)–(2); "Identifiability of the mutual exclusivity model").
* Q. H. Vuong, *Likelihood ratio tests for model selection and non-nested hypotheses*,
  Econometrica 57 (1989), 307–333, <https://doi.org/10.2307/1912557>.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.MutualExclusivity

open Finset Filter Topology

variable {n : ℕ}

/-! ### The generative model -/

/-- **Observation law of the generative mutual exclusivity model.** The probability
`P(Y = y | T = t)` of observing the alteration status `y` of a gene whose true status is `t`:
a true `0` is observed as `1` (a false positive) with probability `α` and as `0` with probability
`1 - α`, and a true `1` is observed as `0` (a false negative) with probability `β` and as `1`
with probability `1 - β`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model". -/
def observationProb (α β : ℝ) (t y : Bool) : ℝ :=
  if t then (if y then 1 - β else β) else (if y then α else 1 - α)

/-- **True alteration law of the generative mutual exclusivity model.** The probability that a
gene has true alteration status `t`, given the coverage indicator `c` of its patient and whether
the gene is the exclusively altered gene `X` (`e = true`) or not (`e = false`): in a covered
patient (`c = true`) the exclusive gene is altered with probability `1` and every other gene with
the impurity probability `δ`; in an uncovered patient (`c = false`) no gene is altered.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model". -/
def trueStatusProb (δ : ℝ) (c e t : Bool) : ℝ :=
  if c then (if e then (if t then 1 else 0) else (if t then δ else 1 - δ))
  else (if t then 0 else 1)

/-- **Complete-data likelihood of the generative mutual exclusivity model.** For a pattern of
`n` genes, the joint probability that a patient has coverage indicator `c`, exclusively altered
gene `x`, true alteration statuses `t` and observed statuses `y`:
`P(C = c) · P(X = x) · ∏_g P(T g = t g | c, g = x) P(Y g = y g | T g = t g)`, where
`P(C = true) = γ`, `P(C = false) = 1 - γ` and `P(X = x) = 1 / n`. The hidden gene `X` is drawn
uniformly whether or not the patient is covered; it affects the alterations only when `c = true`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model", and Text S1, equation (1). -/
def completeLikelihood (γ δ α β : ℝ) (c : Bool) (x : Fin n) (t y : Fin n → Bool) : ℝ :=
  (if c then γ else 1 - γ) * (1 / n) *
    ∏ g, trueStatusProb δ c (decide (g = x)) (t g) * observationProb α β (t g) (y g)

/-- **Row likelihood of the generative mutual exclusivity model.** The probability
`P(y | γ, δ, α, β)` of an observed row `y` of `n` alteration statuses: the complete-data
likelihood `completeLikelihood` summed over the hidden coverage indicator, exclusive gene and
true statuses.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model", and Text S1, equation (2). -/
def rowLikelihood (γ δ α β : ℝ) (y : Fin n → Bool) : ℝ :=
  ∑ c : Bool, ∑ x : Fin n, ∑ t : Fin n → Bool, completeLikelihood γ δ α β c x t y

/-- **Number of observed alterations in a row.** The number `k` of genes `g` with `y g = true`
in a row `y` of alteration statuses.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model". -/
def alterationCount (y : Fin n → Bool) : ℕ :=
  #{g | y g = true}

/-- **Observed alteration probability of a non-exclusive gene.** In a covered patient, a gene
other than the exclusive one is truly altered with probability `δ` and then observed altered with
probability `1 - β`, or truly unaltered and then observed altered with probability `α`, so it is
observed altered with probability `d = δ (1 - β) + (1 - δ) α`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Text S1,
"Likelihood in the mutual exclusivity model". -/
def nonExclusiveObservedProb (δ α β : ℝ) : ℝ :=
  δ * (1 - β) + (1 - δ) * α

/-- **Row-count likelihood of the generative mutual exclusivity model.** The probability `pₖ` of
one specific observed row of `n` genes with exactly `k` ones (`0 ≤ k ≤ n`):
`pₖ = (1 - γ) αᵏ (1 - α)ⁿ⁻ᵏ + (γ / n) (k (1 - β) dᵏ⁻¹ (1 - d)ⁿ⁻ᵏ + (n - k) β dᵏ (1 - d)ⁿ⁻ᵏ⁻¹)`,
with `d = δ (1 - β) + (1 - δ) α` (`nonExclusiveObservedProb`). The first term is an uncovered
patient, in whom every one is a false positive; in the second, the exclusive gene is one of the
`k` observed ones or one of the `n - k` observed zeros. For `1 ≤ k ≤ n - 1` this is the source's
`(1 - γ) αᵏ (1 - α)ⁿ⁻ᵏ + (γ / n) dᵏ⁻¹ (1 - d)ⁿ⁻ᵏ⁻¹ (k (1 - β) (1 - d) + (n - k) β d)`; the form
here also covers `k = 0` and `k = n` without negative exponents (exponents are natural numbers,
and the truncated `k - 1` and `n - k - 1` occur only in terms with the factor `k`, respectively
`n - k`, equal to zero).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (1), and Text S1, equation (2). -/
def rowCountLikelihood (γ δ α β : ℝ) (n k : ℕ) : ℝ :=
  (1 - γ) * α ^ k * (1 - α) ^ (n - k) +
    γ / n * (k * (1 - β) * nonExclusiveObservedProb δ α β ^ (k - 1) *
        (1 - nonExclusiveObservedProb δ α β) ^ (n - k) +
      ((n - k : ℕ) : ℝ) * β * nonExclusiveObservedProb δ α β ^ k *
        (1 - nonExclusiveObservedProb δ α β) ^ (n - k - 1))

/-! ### Data likelihood -/

/-- **Row counts of a data matrix.** For a data matrix `Y` with `N` rows (patients) and `n`
columns (genes), the number `cₖ` of rows with exactly `k` ones.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (2). -/
def rowCounts {N : ℕ} (Y : Fin N → Fin n → Bool) (k : ℕ) : ℕ :=
  #{i | alterationCount (Y i) = k}

/-- **Likelihood of a data matrix under the mutual exclusivity model.** The product over the
`N` rows (patients, independent) of their row likelihoods.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (2). -/
def dataLikelihood {N : ℕ} (γ δ α β : ℝ) (Y : Fin N → Fin n → Bool) : ℝ :=
  ∏ i, rowLikelihood γ δ α β (Y i)

/-- **Mutual exclusivity likelihood from row counts.** For row counts `c` of a pattern of `n`
genes (`c k` rows with exactly `k` ones, `0 ≤ k ≤ n`), the likelihood `∏_{k=0}^{n} pₖ ^ cₖ`,
with `pₖ = rowCountLikelihood γ δ α β n k`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (2). -/
def countLikelihood (γ δ α β : ℝ) (n : ℕ) (c : ℕ → ℕ) : ℝ :=
  ∏ k ∈ range (n + 1), rowCountLikelihood γ δ α β n k ^ c k

/-- **Mutual exclusivity log-likelihood from row counts.** For row counts `c` of a pattern of
`n` genes, `∑_{k=0}^{n} cₖ log pₖ`, with `pₖ = rowCountLikelihood γ δ α β n k`. Lean's
`Real.log 0 = 0` makes this the logarithm of `countLikelihood` only when that likelihood is
positive (`log_countLikelihood`); at a parameter of likelihood zero, the log-likelihood is `-∞`
by the usual convention.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (2) and "Parameter estimation in the model without errors", equation (3). -/
def logLikelihood (γ δ α β : ℝ) (n : ℕ) (c : ℕ → ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (c k : ℝ) * Real.log (rowCountLikelihood γ δ α β n k)

/-- **Coverage estimate of the error-free mutual exclusivity model.** For row counts `c` of a
pattern of `n` genes, `γ̂ = (∑_{k=1}^{n} cₖ) / N` with `N = ∑_{k=0}^{n} cₖ`: the fraction of
nonempty rows. It equals the source's `1 - c₀ / N` when `N > 0` (and is `0` when `N = 0`).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
def coverageMLE (n : ℕ) (c : ℕ → ℕ) : ℝ :=
  (∑ k ∈ Icc 1 n, (c k : ℝ)) / ∑ k ∈ range (n + 1), (c k : ℝ)

/-- **Impurity estimate of the error-free mutual exclusivity model.** For row counts `c` of a
pattern of `n` genes,
`δ̂ = (∑_{k=1}^{n} (k - 1) cₖ) / ((n - 1) ∑_{k=1}^{n} cₖ)`: the fraction of impure alterations
among the `n - 1` non-exclusive genes of the nonempty rows. It equals the source's
`(∑_{k=1}^{n} k cₖ - N γ̂) / ((n - 1) N γ̂)`. In the degenerate cases `n ≤ 1` (no
non-exclusive gene) and `∑_{k=1}^{n} cₖ = 0` (no nonempty row) the denominator is `0` and, by
Lean's `x / 0 = 0`, the estimate is `0`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
def impurityMLE (n : ℕ) (c : ℕ → ℕ) : ℝ :=
  (∑ k ∈ Icc 1 n, ((k : ℝ) - 1) * c k) / (((n : ℝ) - 1) * ∑ k ∈ Icc 1 n, (c k : ℝ))

/-! ### The independence model -/

/-- **Row likelihood of the independence model.** The probability
`∏_g q_g^{y_g} (1 - q_g)^{1 - y_g}` of an observed row `y` when each gene `g` is altered
independently with probability `q g`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Independence model". -/
def indepRowLikelihood (q : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  ∏ g, if y g then q g else 1 - q g

/-- **Alteration frequency of a gene.** For a data matrix `Y` with `N` rows, the number `N_g` of
rows (patients) with an alteration in gene `g`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Independence model". -/
def alterationFrequency {N : ℕ} (Y : Fin N → Fin n → Bool) (g : Fin n) : ℕ :=
  #{i | Y i g = true}

/-- **Likelihood of a data matrix under the independence model.** The product over the rows of
their independence-model row likelihoods.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Independence model", equation (4) (its logarithm). -/
def indepDataLikelihood {N : ℕ} (q : Fin n → ℝ) (Y : Fin N → Fin n → Bool) : ℝ :=
  ∏ i, indepRowLikelihood q (Y i)

/-- **Estimates of the independence model.** For a data matrix with `N` rows,
`q̂ g = N_g / N`, the alteration frequency of gene `g` (`0` when `N = 0`).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Independence model". -/
def indepMLE {N : ℕ} (Y : Fin N → Fin n → Bool) (g : Fin n) : ℝ :=
  alterationFrequency Y g / N

/-! ### Vuong's statistic -/

/-- **Pointwise log-likelihood ratio of the mutual exclusivity and independence models.**
`log P_ME(y) - log P_IND(y)` for an observed row `y`, at mutual exclusivity parameters
`(γ, δ, α, β)` and independence parameters `q`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Testing for mutual exclusivity". -/
def logLikelihoodRatio (γ δ α β : ℝ) (q : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  Real.log (rowLikelihood γ δ α β y) - Real.log (indepRowLikelihood q y)

/-- **Standard deviation of observations.** For `m` values `ℓ i`,
`σ = √((1 / m) ∑ᵢ (ℓ i - ℓ̄)²)` with mean `ℓ̄ = (1 / m) ∑ᵢ ℓ i`. This definition uses the divisor
`m` (and gives `0` when `m = 0`).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Testing for mutual exclusivity" (the standard deviation of the log-likelihood ratios
across observations). -/
def stdDev {m : ℕ} (ℓ : Fin m → ℝ) : ℝ :=
  √((∑ i, (ℓ i - (∑ j, ℓ j) / m) ^ 2) / m)

/-- **Vuong's statistic with a parameter-count correction.** For `m` pointwise log-likelihood
ratios `ℓ i` of two non-nested models with `kME` and `kIND` free parameters,
`V = (∑ᵢ ℓ i) / (√m σ) - (log m / 2) (kME - kIND)`, where `σ = stdDev ℓ`: the log-likelihood
ratio standardized by `√m σ`, minus the correction `(log m / 2) (kME - kIND)` for the difference
in the numbers of free parameters, subtracted after the standardization as in the source's
equation (5). This differs from Vuong's (1989) adjusted statistic
`(∑ᵢ ℓ i - (log m / 2) (kME - kIND)) / (√m σ)`, which subtracts the correction before the
standardization. A large `V` favours the first model. In the degenerate cases `σ = 0` (all ratios
equal) and `m = 0` (no observation, where also `σ = 0`) the standardization divides by `0`, so by
Lean's `x / 0 = 0` the statistic reduces to the correction term
`-(log m / 2) (kME - kIND)`, which is `0` when `m = 0` (`Real.log 0 = 0`).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Testing for mutual exclusivity", equation (5), after Q. H. Vuong, Econometrica 57
(1989) 307–333. -/
def vuongStatistic {m : ℕ} (ℓ : Fin m → ℝ) (kME kIND : ℕ) : ℝ :=
  (∑ i, ℓ i) / (√(m : ℝ) * stdDev ℓ) - Real.log m / 2 * ((kME : ℝ) - kIND)

/-- **Mutual exclusivity test statistic.** For a data matrix `Y` with `m` rows and `n` genes,
Vuong's statistic (`vuongStatistic`) of the pointwise log-likelihood ratios of the mutual
exclusivity model at `(γ, δ, α, β)` against the independence model at `q`, with `4` free
parameters for the mutual exclusivity model and `n` for the independence model. The test
evaluates it at the maximum likelihood estimates of both models.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Testing for mutual exclusivity", equation (5). -/
def meTestStatistic {m : ℕ} (γ δ α β : ℝ) (q : Fin n → ℝ) (Y : Fin m → Fin n → Bool) : ℝ :=
  vuongStatistic (fun i => logLikelihoodRatio γ δ α β q (Y i)) 4 n

/-- **Parameter-to-distribution map of the mutual exclusivity model.** For a pattern of `n`
genes, the map sending `θ = (γ, δ, α, β)` (`θ 0 = γ`, `θ 1 = δ`, `θ 2 = α`, `θ 3 = β`) to the
row-count likelihoods `(p₀, …, pₙ)`, which determine the probability of every observed row.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Text S1,
"Identifiability of the mutual exclusivity model". -/
def rowProbabilityMap (n : ℕ) (θ : Fin 4 → ℝ) : Fin (n + 1) → ℝ :=
  fun k => rowCountLikelihood (θ 0) (θ 1) (θ 2) (θ 3) n k

/-! ### Row likelihood -/

private theorem sum_range_succ_eq_add_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (n : ℕ) : ∑ k ∈ range (n + 1), f k = f 0 + ∑ k ∈ Icc 1 n, f k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (show 0 < n + 1 by omega), zero_add,
    Ico_add_one_right_eq_Icc]

private theorem prod_range_succ_eq_mul_prod_Icc {M : Type*} [CommMonoid M] (f : ℕ → M)
    (n : ℕ) : ∏ k ∈ range (n + 1), f k = f 0 * ∏ k ∈ Icc 1 n, f k := by
  rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot (show 0 < n + 1 by omega), zero_add,
    Ico_add_one_right_eq_Icc]

private theorem sum_bool_status (δ α β : ℝ) (c e y : Bool) :
    ∑ b : Bool, trueStatusProb δ c e b * observationProb α β b y =
      if c then
        (if e then (if y then 1 - β else β)
        else (if y then nonExclusiveObservedProb δ α β else 1 - nonExclusiveObservedProb δ α β))
      else (if y then α else 1 - α) := by
  cases c <;> cases e <;> cases y <;>
    simp [trueStatusProb, observationProb, nonExclusiveObservedProb]
  ring

private theorem sum_completeLikelihood_hidden (γ δ α β : ℝ) (c : Bool) (x : Fin n)
    (y : Fin n → Bool) :
    ∑ t : Fin n → Bool, completeLikelihood γ δ α β c x t y =
      (if c then γ else 1 - γ) * (1 / n) *
        ∏ g, ∑ b : Bool, trueStatusProb δ c (decide (g = x)) b * observationProb α β b (y g) := by
  rw [Fintype.prod_sum, mul_sum]
  rfl

private theorem prod_ite_bool {ι : Type*} (s : Finset ι) (y : ι → Bool) (a b : ℝ) :
    ∏ g ∈ s, (if y g then a else b) =
      a ^ #{g ∈ s | y g = true} * b ^ #{g ∈ s | ¬ y g = true} := by
  rw [prod_ite, prod_const, prod_const]

private theorem card_not_true (y : Fin n → Bool) :
    #{g | ¬ y g = true} = n - alterationCount y := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun g => y g = true)
  rw [card_univ, Fintype.card_fin] at h
  unfold alterationCount
  omega

private theorem alterationCount_le (y : Fin n → Bool) : alterationCount y ≤ n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun g => y g = true)
  rw [card_univ, Fintype.card_fin] at h
  unfold alterationCount
  omega

/-- The covered part of the row likelihood, for a fixed exclusive gene `x`. -/
private theorem prod_covered (δ α β : ℝ) (x : Fin n) (y : Fin n → Bool) :
    ∏ g : Fin n, (if decide (g = x) then (if y g then 1 - β else β)
        else (if y g then nonExclusiveObservedProb δ α β
          else 1 - nonExclusiveObservedProb δ α β)) =
      if y x then
        (1 - β) * nonExclusiveObservedProb δ α β ^ (alterationCount y - 1) *
          (1 - nonExclusiveObservedProb δ α β) ^ (n - alterationCount y)
      else
        β * nonExclusiveObservedProb δ α β ^ alterationCount y *
          (1 - nonExclusiveObservedProb δ α β) ^ (n - alterationCount y - 1) := by
  set d := nonExclusiveObservedProb δ α β
  rw [← mul_prod_erase univ _ (mem_univ x)]
  have hrest : ∏ g ∈ univ.erase x, (if decide (g = x) then (if y g then 1 - β else β)
      else (if y g then d else 1 - d)) = ∏ g ∈ univ.erase x, (if y g then d else 1 - d) := by
    refine prod_congr rfl fun g hg => ?_
    simp [ne_of_mem_erase hg]
  rw [hrest, prod_ite_bool, filter_erase, filter_erase]
  have hA := card_not_true y
  simp only [decide_true, ↓reduceIte]
  cases hx : y x
  · have hxA : x ∉ ({g | y g = true} : Finset (Fin n)) := by simp [hx]
    have hxB : x ∈ ({g | ¬ y g = true} : Finset (Fin n)) := by simp [hx]
    rw [erase_eq_of_notMem hxA, card_erase_of_mem hxB, hA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold alterationCount
    ring
  · have hxA : x ∈ ({g | y g = true} : Finset (Fin n)) := by simp [hx]
    have hxB : x ∉ ({g | ¬ y g = true} : Finset (Fin n)) := by simp [hx]
    rw [erase_eq_of_notMem hxB, card_erase_of_mem hxA, hA]
    simp only [↓reduceIte]
    unfold alterationCount
    ring

/-- **Row likelihood depends only on the number of observed alterations** (Szczurek and
Beerenwinkel, equation (1)). For a pattern of `n ≥ 1` genes and any parameters `γ, δ, α, β`, the
probability of an observed row `y` with `k` ones, obtained by summing the complete-data
likelihood over the hidden coverage indicator, exclusive gene and true statuses, is
`pₖ = (1 - γ) αᵏ (1 - α)ⁿ⁻ᵏ + (γ / n) (k (1 - β) dᵏ⁻¹ (1 - d)ⁿ⁻ᵏ + (n - k) β dᵏ (1 - d)ⁿ⁻ᵏ⁻¹)`
with `d = δ (1 - β) + (1 - δ) α`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (1), and Text S1, equation (2). -/
theorem rowLikelihood_eq_rowCountLikelihood (hn : 0 < n) (γ δ α β : ℝ) (y : Fin n → Bool) :
    rowLikelihood γ δ α β y = rowCountLikelihood γ δ α β n (alterationCount y) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold rowLikelihood
  simp_rw [sum_completeLikelihood_hidden, sum_bool_status]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← mul_sum, ← mul_sum]
  simp_rw [prod_covered]
  rw [prod_ite_bool, card_not_true, sum_const, card_univ, Fintype.card_fin, sum_ite,
    sum_const, sum_const, card_not_true]
  unfold rowCountLikelihood alterationCount
  simp only [nsmul_eq_mul]
  field_simp
  ring

/-! ### Normalization -/

private theorem sum_choose_mul_pow_pred (x y : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (k * x ^ (k - 1) * y ^ (n - k)) =
      n * (x + y) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', add_pow]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (m + 1) * m.choose k := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    push_cast at h ⊢
    linear_combination x ^ k * y ^ (m - k) * h

private theorem sum_choose_mul_pow_pred' (x y : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (((n - k : ℕ) : ℝ) * x ^ k * y ^ (n - k - 1)) =
      n * (x + y) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, add_pow]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
      mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h : ((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) = (m + 1) * m.choose k := by
      have h' := Nat.choose_mul_succ_eq m k
      exact_mod_cast
        (by rw [← h', mul_comm] : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k)
    rw [show m + 1 - k - 1 = m - k by omega]
    push_cast at h ⊢
    linear_combination x ^ k * y ^ (m - k) * h

/-- **Normalization of the row-count likelihoods** (Szczurek and Beerenwinkel). For a pattern of
`n ≥ 1` genes and any parameters, `∑_{k=0}^{n} C(n, k) pₖ = 1`: each of the `C(n, k)` rows with
`k` ones has probability `pₖ`, and these probabilities add up to one. (For parameters in
`[0, 1]`, `pₖ ≥ 0` as well, `rowCountLikelihood_nonneg`.)

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equations (1)–(2). -/
theorem sum_choose_mul_rowCountLikelihood (hn : 0 < n) (γ δ α β : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * rowCountLikelihood γ δ α β n k = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set d := nonExclusiveObservedProb δ α β
  have hsplit : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * rowCountLikelihood γ δ α β n k =
      (1 - γ) * (α ^ k * (1 - α) ^ (n - k) * n.choose k) +
        γ / n * ((1 - β) * ((n.choose k : ℝ) * (k * d ^ (k - 1) * (1 - d) ^ (n - k))) +
          β * ((n.choose k : ℝ) * (((n - k : ℕ) : ℝ) * d ^ k * (1 - d) ^ (n - k - 1)))) := by
    intro k _
    unfold rowCountLikelihood
    ring
  rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum,
    ← mul_sum, sum_choose_mul_pow_pred, sum_choose_mul_pow_pred', ← add_pow]
  simp only [add_sub_cancel, one_pow]
  field_simp
  ring

/-- **The complete-data likelihood is a probability distribution.** For a pattern of `n ≥ 1`
genes and any parameters, the complete-data likelihood summed over all coverage indicators,
exclusive genes, true statuses and observed statuses is `1`. (For parameters in `[0, 1]` every
term is nonnegative, `completeLikelihood_nonneg`.)

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model", and Text S1, equation (1). -/
theorem sum_completeLikelihood (hn : 0 < n) (γ δ α β : ℝ) :
    ∑ c : Bool, ∑ x : Fin n, ∑ t : Fin n → Bool, ∑ y : Fin n → Bool,
      completeLikelihood γ δ α β c x t y = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy : ∀ c x t, ∑ y : Fin n → Bool, completeLikelihood γ δ α β c x t y =
      (if c then γ else 1 - γ) * (1 / n) * ∏ g, trueStatusProb δ c (decide (g = x)) (t g) := by
    intro c x t
    unfold completeLikelihood
    rw [← mul_sum]
    congr 1
    calc ∑ y : Fin n → Bool, ∏ g, trueStatusProb δ c (decide (g = x)) (t g) *
          observationProb α β (t g) (y g)
        = ∏ g, ∑ b : Bool, trueStatusProb δ c (decide (g = x)) (t g) *
          observationProb α β (t g) b :=
          (Fintype.prod_sum fun g b => trueStatusProb δ c (decide (g = x)) (t g) *
            observationProb α β (t g) b).symm
      _ = ∏ g, trueStatusProb δ c (decide (g = x)) (t g) := by
          refine prod_congr rfl fun g _ => ?_
          rw [← mul_sum, Fintype.sum_bool]
          cases t g <;> simp [observationProb]
  have ht : ∀ (c : Bool) (x : Fin n),
      ∑ t : Fin n → Bool, ∏ g, trueStatusProb δ c (decide (g = x)) (t g) = 1 := by
    intro c x
    rw [← Fintype.prod_sum]
    refine prod_eq_one fun g _ => ?_
    rw [Fintype.sum_bool]
    cases c <;> cases decide (g = x) <;> simp [trueStatusProb]
  simp_rw [hy, ← mul_sum, ht, sum_const, card_univ, Fintype.card_fin, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, nsmul_eq_mul]
  field_simp
  ring

/-- **The complete-data likelihood is nonnegative.** For parameters `γ, δ, α, β ∈ [0, 1]`, the
complete-data likelihood of every coverage indicator, exclusive gene, true statuses and observed
statuses is nonnegative.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model". -/
theorem completeLikelihood_nonneg {γ δ α β : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (c : Bool) (x : Fin n) (t y : Fin n → Bool) : 0 ≤ completeLikelihood γ δ α β c x t y := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hβ0, hβ1⟩ := hβ
  unfold completeLikelihood
  refine mul_nonneg (mul_nonneg (by split_ifs <;> linarith) (by positivity))
    (prod_nonneg fun g _ => mul_nonneg ?_ ?_)
  · unfold trueStatusProb
    split_ifs <;> linarith
  · unfold observationProb
    split_ifs <;> linarith

/-- **The row likelihoods add up to one.** For a pattern of `n ≥ 1` genes and any parameters,
`∑_y P(y | γ, δ, α, β) = 1` over all `2ⁿ` observed rows.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Generative mutual exclusivity model". -/
theorem sum_rowLikelihood (hn : 0 < n) (γ δ α β : ℝ) :
    ∑ y : Fin n → Bool, rowLikelihood γ δ α β y = 1 := by
  rw [← sum_completeLikelihood hn γ δ α β]
  unfold rowLikelihood
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

/-- **Row-count likelihoods are nonnegative.** For parameters `γ, δ, α, β ∈ [0, 1]`, every
`pₖ = rowCountLikelihood γ δ α β n k` is nonnegative.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (1). -/
theorem rowCountLikelihood_nonneg {γ δ α β : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (n k : ℕ) : 0 ≤ rowCountLikelihood γ δ α β n k := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hβ0, hβ1⟩ := hβ
  have hd0 : 0 ≤ nonExclusiveObservedProb δ α β := by
    unfold nonExclusiveObservedProb
    have : 0 ≤ 1 - β := by linarith
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have hd1 : 0 ≤ 1 - nonExclusiveObservedProb δ α β := by
    have h : 1 - nonExclusiveObservedProb δ α β = δ * β + (1 - δ) * (1 - α) := by
      unfold nonExclusiveObservedProb
      ring
    have : 0 ≤ 1 - α := by linarith
    have : 0 ≤ 1 - δ := by linarith
    rw [h]
    positivity
  have h1γ : 0 ≤ 1 - γ := by linarith
  have h1α : 0 ≤ 1 - α := by linarith
  have h1β : 0 ≤ 1 - β := by linarith
  unfold rowCountLikelihood
  positivity

/-! ### The error-free model -/

/-- **Empty-row probability of the error-free model.** With no false positives or negatives
(`α = β = 0`), an observed row of zeros has probability `p₀ = 1 - γ`: it comes from an uncovered
patient.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
theorem rowCountLikelihood_errorFree_zero (γ δ : ℝ) (n : ℕ) :
    rowCountLikelihood γ δ 0 0 n 0 = 1 - γ := by
  simp [rowCountLikelihood]

/-- **Nonempty-row probability of the error-free model.** With no false positives or negatives
(`α = β = 0`), a specific observed row of `n` genes with `k ≥ 1` ones has probability
`pₖ = γ (k / n) δᵏ⁻¹ (1 - δ)ⁿ⁻ᵏ`: the patient is covered, the exclusive gene is one of the `k`
ones (probability `k / n`), and exactly the other `k - 1` of the `n - 1` remaining genes carry
impure alterations.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
theorem rowCountLikelihood_errorFree (γ δ : ℝ) {n k : ℕ} (hk : 1 ≤ k) :
    rowCountLikelihood γ δ 0 0 n k = γ * (k / n) * δ ^ (k - 1) * (1 - δ) ^ (n - k) := by
  simp only [rowCountLikelihood, nonExclusiveObservedProb, zero_pow (by omega : k ≠ 0)]
  ring

/-- **Normalization of the error-free model.** For a pattern of `n ≥ 1` genes and any `δ`,
`∑_{k=1}^{n} C(n, k) (k / n) δᵏ⁻¹ (1 - δ)ⁿ⁻ᵏ = 1`: in the error-free model, the nonempty rows of
a covered patient have total probability one.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
theorem sum_choose_errorFree (hn : 0 < n) (δ : ℝ) :
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * ((k / n) * δ ^ (k - 1) * (1 - δ) ^ (n - k)) = 1 := by
  have h := sum_choose_mul_rowCountLikelihood hn 1 δ 0 0
  rw [sum_range_succ_eq_add_sum_Icc, rowCountLikelihood_errorFree_zero, sub_self, mul_zero,
    zero_add] at h
  refine (sum_congr rfl fun k hk => ?_).trans h
  rw [rowCountLikelihood_errorFree 1 δ (mem_Icc.mp hk).1, one_mul]

/-! ### Data likelihood from row counts -/

/-- **The data likelihood depends only on the row counts** (Szczurek and Beerenwinkel,
equation (2)). For a pattern of `n ≥ 1` genes and a data matrix `Y` with `N` independent rows,
the likelihood `∏ᵢ P(Y i | γ, δ, α, β)` equals `∏_{k=0}^{n} pₖ ^ cₖ`, where `cₖ` is the number of
rows with exactly `k` ones (`rowCounts`).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (2). -/
theorem dataLikelihood_eq_countLikelihood (hn : 0 < n) {N : ℕ} (γ δ α β : ℝ)
    (Y : Fin N → Fin n → Bool) :
    dataLikelihood γ δ α β Y = countLikelihood γ δ α β n (rowCounts Y) := by
  unfold dataLikelihood countLikelihood rowCounts
  simp_rw [rowLikelihood_eq_rowCountLikelihood hn]
  rw [← prod_fiberwise_of_maps_to (t := range (n + 1)) (g := fun i => alterationCount (Y i))
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (alterationCount_le _)))]
  refine prod_congr rfl fun k _ => ?_
  rw [prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], prod_const]

/-- **Logarithm of the row-count likelihood.** For row counts `c` of a pattern of `n` genes and
any parameters at which the likelihood `∏_{k=0}^{n} pₖ ^ cₖ` is positive, its logarithm is the
log-likelihood `∑_{k=0}^{n} cₖ log pₖ`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, equation (2) and "Parameter estimation in the model without errors". -/
theorem log_countLikelihood {γ δ α β : ℝ} {c : ℕ → ℕ} (hL : 0 < countLikelihood γ δ α β n c) :
    Real.log (countLikelihood γ δ α β n c) = logLikelihood γ δ α β n c := by
  unfold countLikelihood at hL ⊢
  unfold logLikelihood
  rw [Real.log_prod fun k hk h0 => hL.ne' (prod_eq_zero hk h0)]
  simp_rw [Real.log_pow]

/-- **Log-likelihood of the error-free model** (Szczurek and Beerenwinkel, equation (3)). For
row counts `c` of a pattern of `n` genes, `α = β = 0`, coverage `γ > 0` and impurity
`δ ∈ (0, 1)`, the log-likelihood is
`c₀ log (1 - γ) + ∑_{k=1}^{n} cₖ (log γ + log (k / n) + (k - 1) log δ + (n - k) log (1 - δ))`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors", equation (3). -/
theorem logLikelihood_errorFree {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (c : ℕ → ℕ) :
    logLikelihood γ δ 0 0 n c = c 0 * Real.log (1 - γ) +
      ∑ k ∈ Icc 1 n, (c k : ℝ) * (Real.log γ + Real.log (k / n) + ((k : ℝ) - 1) * Real.log δ +
        ((n : ℝ) - k) * Real.log (1 - δ)) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hδ1' : 0 < 1 - δ := by linarith
  unfold logLikelihood
  rw [sum_range_succ_eq_add_sum_Icc, rowCountLikelihood_errorFree_zero]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.mp hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (h1.trans h2)
  rw [rowCountLikelihood_errorFree γ δ h1, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hγ.ne' (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]

/-! ### Maximum likelihood in the error-free model -/

/-- The binomial kernel `x ↦ xᵃ (1 - x)ᵇ` at its maximizer `a / (a + b)` is positive. -/
private theorem kernel_pos (a b : ℕ) :
    0 < ((a : ℝ) / (a + b)) ^ a * (1 - (a : ℝ) / (a + b)) ^ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [ha.ne']
  have hs : (0 : ℝ) < a + b := by positivity
  have h1 : 0 < 1 - (a : ℝ) / (a + b) := by
    rw [sub_pos, div_lt_one hs]
    exact_mod_cast (by omega : a < a + b)
  exact mul_pos (pow_pos (by positivity) _) (pow_pos h1 _)

/-- The binomial kernel `x ↦ xᵃ (1 - x)ᵇ` on `[0, 1]`, for `a + b > 0`, has the unique maximizer
`a / (a + b)`. -/
private theorem kernel_lt {a b : ℕ} (hab : 0 < a + b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : x ≠ (a : ℝ) / (a + b)) :
    x ^ a * (1 - x) ^ b < ((a : ℝ) / (a + b)) ^ a * (1 - (a : ℝ) / (a + b)) ^ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : b ≠ 0 := by omega
    simp only [Nat.cast_zero, zero_div, pow_zero, one_mul, sub_zero, one_pow, zero_add] at hx ⊢
    exact pow_lt_one₀ (by linarith) (by linarith [lt_of_le_of_ne hx0 (Ne.symm hx)]) hb
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [Nat.cast_zero, add_zero, div_self ha', pow_zero, mul_one, one_pow] at hx ⊢
    exact pow_lt_one₀ hx0 (lt_of_le_of_ne hx1 hx) ha.ne'
  set p : ℝ := (a : ℝ) / (a + b) with hp
  have hs : (0 : ℝ) < a + b := by positivity
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hp0 : 0 < p := by positivity
  have hq : 1 - p = b / (a + b) := by
    rw [hp]
    field_simp
    ring
  have hp1 : 0 < 1 - p := by
    rw [hq]
    positivity
  have hrhs : 0 < p ^ a * (1 - p) ^ b := by positivity
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · rw [zero_pow ha.ne', zero_mul]
    exact hrhs
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · rw [sub_self, zero_pow hb.ne', mul_zero]
    exact hrhs
  have hx2 : 0 < 1 - x := by linarith
  have hl : 0 < x ^ a * (1 - x) ^ b := by positivity
  rw [← Real.log_lt_log_iff hl hrhs, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow]
  have h1 : Real.log (x / p) < x / p - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) fun h => hx ((div_eq_one_iff_eq hp0.ne').mp h)
  have h2 : Real.log ((1 - x) / (1 - p)) ≤ (1 - x) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx0'.ne' hp0.ne'] at h1
  rw [Real.log_div hx2.ne' hp1.ne'] at h2
  have key : (a : ℝ) * (x / p - 1) + b * ((1 - x) / (1 - p) - 1) = 0 := by
    rw [hq, hp]
    field_simp
    ring
  have e1 := mul_lt_mul_of_pos_left h1 haR
  have e2 := mul_le_mul_of_nonneg_left h2 hbR.le
  linarith

private theorem kernel_le {a b : ℕ} (hab : 0 < a + b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ a * (1 - x) ^ b ≤ ((a : ℝ) / (a + b)) ^ a * (1 - (a : ℝ) / (a + b)) ^ b := by
  by_cases hx : x = (a : ℝ) / (a + b)
  · rw [hx]
  · exact (kernel_lt hab hx0 hx1 hx).le

/-- The error-free likelihood factors into a coverage part, an impurity part and a constant. -/
private theorem countLikelihood_errorFree_eq (γ δ : ℝ) (c : ℕ → ℕ) :
    countLikelihood γ δ 0 0 n c =
      γ ^ (∑ k ∈ Icc 1 n, c k) * (1 - γ) ^ c 0 *
        (δ ^ (∑ k ∈ Icc 1 n, (k - 1) * c k) * (1 - δ) ^ (∑ k ∈ Icc 1 n, (n - k) * c k)) *
        ∏ k ∈ Icc 1 n, ((k : ℝ) / n) ^ c k := by
  unfold countLikelihood
  rw [prod_range_succ_eq_mul_prod_Icc, rowCountLikelihood_errorFree_zero,
    prod_congr rfl fun k hk => by rw [rowCountLikelihood_errorFree γ δ (mem_Icc.mp hk).1]]
  simp only [mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum]
  ring

/-- The row-count sums of the error-free model, as reals. -/
private theorem errorFree_estimates (hn : 2 ≤ n) (c : ℕ → ℕ) :
    coverageMLE n c = ((∑ k ∈ Icc 1 n, c k : ℕ) : ℝ) / ((∑ k ∈ Icc 1 n, c k : ℕ) + (c 0 : ℝ)) ∧
      impurityMLE n c = ((∑ k ∈ Icc 1 n, (k - 1) * c k : ℕ) : ℝ) /
        ((∑ k ∈ Icc 1 n, (k - 1) * c k : ℕ) + ((∑ k ∈ Icc 1 n, (n - k) * c k : ℕ) : ℝ)) ∧
      ∑ k ∈ Icc 1 n, (k - 1) * c k + ∑ k ∈ Icc 1 n, (n - k) * c k =
        (n - 1) * ∑ k ∈ Icc 1 n, c k := by
  have hSF : ∑ k ∈ Icc 1 n, (k - 1) * c k + ∑ k ∈ Icc 1 n, (n - k) * c k =
      (n - 1) * ∑ k ∈ Icc 1 n, c k := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    rw [← add_mul]
    congr 1
    omega
  refine ⟨?_, ?_, hSF⟩
  · unfold coverageMLE
    rw [sum_range_succ_eq_add_sum_Icc]
    push_cast
    ring
  · unfold impurityMLE
    have hden := congrArg (Nat.cast : ℕ → ℝ) hSF
    rw [Nat.cast_add] at hden
    rw [hden]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.cast_sub (mem_Icc.mp hk).1, Nat.cast_one]

/-- **When the impurity estimate is below one.** For row counts `c` of a pattern of `n ≥ 2` genes
with at least one nonempty row, `δ̂ < 1` (`impurityMLE`) exactly when some nonempty row has fewer
than `n` ones (`cₖ ≠ 0` for some `1 ≤ k < n`); otherwise `δ̂ = 1`
(`errorFree_supremum_not_attained`).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
theorem impurityMLE_lt_one_iff (hn : 2 ≤ n) (c : ℕ → ℕ) (hM : 0 < ∑ k ∈ Icc 1 n, c k) :
    impurityMLE n c < 1 ↔ ∃ k ∈ Ico 1 n, c k ≠ 0 := by
  obtain ⟨-, himp, hSF⟩ := errorFree_estimates hn c
  set S := ∑ k ∈ Icc 1 n, (k - 1) * c k
  set F := ∑ k ∈ Icc 1 n, (n - k) * c k
  have hSFpos : 0 < S + F := by
    rw [hSF]
    exact Nat.mul_pos (by omega) hM
  have hSFR : (0 : ℝ) < S + F := by exact_mod_cast hSFpos
  rw [himp, div_lt_one hSFR]
  constructor
  · intro h
    have hF : F ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, add_zero] at h
      exact lt_irrefl _ h
    obtain ⟨k, hk, hk0⟩ := exists_ne_zero_of_sum_ne_zero hF
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    refine ⟨k, mem_Ico.mpr ⟨h1, ?_⟩, fun h0 => hk0 (by rw [h0, mul_zero])⟩
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · simp at hk0
    · exact hlt
  · rintro ⟨k, hk, hck⟩
    obtain ⟨h1, h2⟩ := mem_Ico.mp hk
    have hle : (n - k) * c k ≤ F :=
      single_le_sum (f := fun k => (n - k) * c k) (fun _ _ => Nat.zero_le _)
        (mem_Icc.mpr ⟨h1, h2.le⟩)
    have hpos : 0 < (n - k) * c k := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hck)
    have hFR : (0 : ℝ) < F := by exact_mod_cast hpos.trans_le hle
    linarith

/-- **Maximum likelihood estimates of the error-free mutual exclusivity model** (Szczurek and
Beerenwinkel). Let `c` be the row counts of a pattern of `n ≥ 2` genes (`cₖ` rows with exactly
`k` ones, `0 ≤ k ≤ n`), with at least one nonempty row (`∑_{k=1}^{n} cₖ > 0`), and let
`γ̂ = (∑_{k=1}^{n} cₖ) / N` (`coverageMLE`, `N = ∑_{k=0}^{n} cₖ`) and
`δ̂ = (∑_{k=1}^{n} (k - 1) cₖ) / ((n - 1) ∑_{k=1}^{n} cₖ)` (`impurityMLE`). If `δ̂ < 1` (some
nonempty row has fewer than `n` ones, `impurityMLE_lt_one_iff`), then
`γ̂ ∈ [0, 1]`, `δ̂ ∈ [0, 1)`, the likelihood `∏ₖ pₖ ^ cₖ` of the error-free model
(`α = β = 0`) is positive at `(γ̂, δ̂)`, and `(γ̂, δ̂)` is its unique maximizer over
`γ ∈ [0, 1]`, `δ ∈ [0, 1)`: every other parameter pair has a strictly smaller likelihood. The
likelihood is `γ^M (1 - γ)^{c₀} · δ^S (1 - δ)^F` times a positive constant, with
`M = ∑_{k≥1} cₖ`, `S = ∑_{k≥1} (k - 1) cₖ` and `F = ∑_{k≥1} (n - k) cₖ`, and each of the two
factors is a binomial kernel with unique maximizer `γ̂ = M / (M + c₀)`, respectively
`δ̂ = S / (S + F)`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
theorem errorFree_mle (hn : 2 ≤ n) (c : ℕ → ℕ) (hM : 0 < ∑ k ∈ Icc 1 n, c k)
    (hδ : impurityMLE n c < 1) :
    coverageMLE n c ∈ Set.Icc (0 : ℝ) 1 ∧ impurityMLE n c ∈ Set.Ico (0 : ℝ) 1 ∧
      0 < countLikelihood (coverageMLE n c) (impurityMLE n c) 0 0 n c ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ δ ∈ Set.Ico (0 : ℝ) 1,
        (γ, δ) ≠ (coverageMLE n c, impurityMLE n c) →
          countLikelihood γ δ 0 0 n c <
            countLikelihood (coverageMLE n c) (impurityMLE n c) 0 0 n c := by
  have hn0 : 0 < n := by omega
  obtain ⟨hcov, himp, hSF⟩ := errorFree_estimates hn c
  have hL := countLikelihood_errorFree_eq (n := n) (c := c)
  set M := ∑ k ∈ Icc 1 n, c k
  set S := ∑ k ∈ Icc 1 n, (k - 1) * c k
  set F := ∑ k ∈ Icc 1 n, (n - k) * c k
  set K := ∏ k ∈ Icc 1 n, ((k : ℝ) / n) ^ c k
  have hK : 0 < K := prod_pos fun k hk => pow_pos (div_pos
    (by exact_mod_cast (mem_Icc.mp hk).1) (by exact_mod_cast hn0)) _
  have hSFpos : 0 < S + F := by
    rw [hSF]
    exact Nat.mul_pos (by omega) hM
  have hMc : 0 < M + c 0 := by omega
  have hγhat : coverageMLE n c ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hcov]
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith [(c 0).cast_nonneg (α := ℝ)])
      (by positivity)⟩
  have hδhat : impurityMLE n c ∈ Set.Ico (0 : ℝ) 1 := ⟨by rw [himp]; positivity, hδ⟩
  have hG : 0 < (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 := by
    rw [hcov]
    exact kernel_pos M (c 0)
  have hD : 0 < (impurityMLE n c) ^ S * (1 - impurityMLE n c) ^ F := by
    rw [himp]
    exact kernel_pos S F
  refine ⟨hγhat, hδhat, ?_, ?_⟩
  · rw [hL]
    positivity
  intro γ hγ δ hδ' hne
  rw [hL, hL]
  have hGle : γ ^ M * (1 - γ) ^ c 0 ≤ (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 := by
    rw [hcov]
    exact kernel_le hMc hγ.1 hγ.2
  have hDle : δ ^ S * (1 - δ) ^ F ≤ (impurityMLE n c) ^ S * (1 - impurityMLE n c) ^ F := by
    rw [himp]
    exact kernel_le hSFpos hδ'.1 hδ'.2.le
  have hγ0 : 0 ≤ γ ^ M * (1 - γ) ^ c 0 := by
    have : 0 ≤ 1 - γ := by linarith [hγ.2]
    have := hγ.1
    positivity
  refine mul_lt_mul_of_pos_right ?_ hK
  by_cases hγe : γ = coverageMLE n c
  · have hδe : δ ≠ impurityMLE n c := fun h => hne (by rw [hγe, h])
    have hDlt : δ ^ S * (1 - δ) ^ F < (impurityMLE n c) ^ S * (1 - impurityMLE n c) ^ F := by
      rw [himp]
      exact kernel_lt hSFpos hδ'.1 hδ'.2.le (by rwa [← himp])
    rw [hγe]
    exact mul_lt_mul_of_pos_left hDlt hG
  · have hGlt : γ ^ M * (1 - γ) ^ c 0 < (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 := by
      rw [hcov]
      exact kernel_lt hMc hγ.1 hγ.2 (by rwa [← hcov])
    calc γ ^ M * (1 - γ) ^ c 0 * (δ ^ S * (1 - δ) ^ F)
        ≤ γ ^ M * (1 - γ) ^ c 0 * ((impurityMLE n c) ^ S * (1 - impurityMLE n c) ^ F) :=
          mul_le_mul_of_nonneg_left hDle hγ0
      _ < _ := mul_lt_mul_of_pos_right hGlt hD

/-- **The error-free estimates maximize the log-likelihood** (Szczurek and Beerenwinkel). Under
the hypotheses of `errorFree_mle` (`n ≥ 2` genes, at least one nonempty row, `δ̂ < 1`), the
error-free log-likelihood `∑ₖ cₖ log pₖ` at `(γ̂, δ̂)` is strictly larger than at every other
`γ ∈ [0, 1]`, `δ ∈ [0, 1)` of positive likelihood (at a parameter of likelihood zero the
log-likelihood is `-∞`).

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors". -/
theorem errorFree_mle_logLikelihood (hn : 2 ≤ n) (c : ℕ → ℕ) (hM : 0 < ∑ k ∈ Icc 1 n, c k)
    (hδ : impurityMLE n c < 1) :
    ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ δ ∈ Set.Ico (0 : ℝ) 1,
      (γ, δ) ≠ (coverageMLE n c, impurityMLE n c) → 0 < countLikelihood γ δ 0 0 n c →
        logLikelihood γ δ 0 0 n c < logLikelihood (coverageMLE n c) (impurityMLE n c) 0 0 n c := by
  obtain ⟨-, -, hpos, hlt⟩ := errorFree_mle hn c hM hδ
  intro γ hγ δ hδ' hne hL
  rw [← log_countLikelihood hL, ← log_countLikelihood hpos]
  exact Real.log_lt_log hL (hlt γ hγ δ hδ' hne)

/-- **The impurity supremum is not attained when every nonempty row is full** (Szczurek and
Beerenwinkel). Let `c` be the row counts of a pattern of `n ≥ 2` genes with at least one nonempty
row, every nonempty row consisting of ones only (`cₖ = 0` for `1 ≤ k < n`). Then the impurity
estimate is `δ̂ = 1`, outside the parameter range `[0, 1)`; the supremum of the error-free
likelihood over `γ ∈ [0, 1]`, `δ ∈ [0, 1)` is the likelihood at `(γ̂, 1)`; and every `(γ, δ)`
in the parameter range has a strictly smaller likelihood, so the supremum is not attained.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Parameter estimation in the model without errors" (the impurity range `δ ∈ [0, 1)`). -/
theorem errorFree_supremum_not_attained (hn : 2 ≤ n) (c : ℕ → ℕ)
    (hM : 0 < ∑ k ∈ Icc 1 n, c k) (hfull : ∀ k ∈ Ico 1 n, c k = 0) :
    impurityMLE n c = 1 ∧
      IsLUB {L | ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ δ ∈ Set.Ico (0 : ℝ) 1, countLikelihood γ δ 0 0 n c = L}
        (countLikelihood (coverageMLE n c) 1 0 0 n c) ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ δ ∈ Set.Ico (0 : ℝ) 1,
        countLikelihood γ δ 0 0 n c < countLikelihood (coverageMLE n c) 1 0 0 n c := by
  have hn0 : 0 < n := by omega
  obtain ⟨hcov, himp, hSF⟩ := errorFree_estimates hn c
  have hL := countLikelihood_errorFree_eq (n := n) (c := c)
  set M := ∑ k ∈ Icc 1 n, c k
  set S := ∑ k ∈ Icc 1 n, (k - 1) * c k
  set F := ∑ k ∈ Icc 1 n, (n - k) * c k
  set K := ∏ k ∈ Icc 1 n, ((k : ℝ) / n) ^ c k
  have hF : F = 0 := by
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · simp
    · rw [hfull k (mem_Ico.mpr ⟨h1, hlt⟩), mul_zero]
  have hS : 0 < S := by
    have h := hSF
    rw [hF, add_zero] at h
    rw [h]
    exact Nat.mul_pos (by omega) hM
  have hK : 0 < K := prod_pos fun k hk => pow_pos (div_pos
    (by exact_mod_cast (mem_Icc.mp hk).1) (by exact_mod_cast hn0)) _
  have hMc : 0 < M + c 0 := by omega
  have hG : 0 < (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 := by
    rw [hcov]
    exact kernel_pos M (c 0)
  set A := (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 * K with hA
  have hA0 : 0 < A := mul_pos hG hK
  have hf : ∀ δ, countLikelihood (coverageMLE n c) δ 0 0 n c = A * δ ^ S := by
    intro δ
    rw [hL, hF, pow_zero, mul_one, hA]
    ring
  have hbound : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ δ ∈ Set.Ico (0 : ℝ) 1,
      countLikelihood γ δ 0 0 n c < countLikelihood (coverageMLE n c) 1 0 0 n c := by
    intro γ hγ δ hδ
    rw [hf, one_pow, mul_one, hL, hF, pow_zero, mul_one, hA]
    have hGle : γ ^ M * (1 - γ) ^ c 0 ≤ (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 := by
      rw [hcov]
      exact kernel_le hMc hγ.1 hγ.2
    have hδS : δ ^ S < 1 := pow_lt_one₀ hδ.1 hδ.2 hS.ne'
    have hδ0 : 0 ≤ δ ^ S := pow_nonneg hδ.1 S
    calc γ ^ M * (1 - γ) ^ c 0 * δ ^ S * K
        ≤ (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 * δ ^ S * K := by
          gcongr
      _ < (coverageMLE n c) ^ M * (1 - coverageMLE n c) ^ c 0 * 1 * K := by
          gcongr
      _ = _ := by ring
  refine ⟨?_, ⟨?_, ?_⟩, hbound⟩
  · rw [himp, hF, Nat.cast_zero, add_zero, div_self (by exact_mod_cast hS.ne')]
  · rintro L ⟨γ, hγ, δ, hδ, rfl⟩
    exact (hbound γ hγ δ hδ).le
  · intro b hb
    have hmono : MonotoneOn (fun δ : ℝ => A * δ ^ S) (Set.Ico 0 1) := fun x hx y _ hxy =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy S) hA0.le
    have hlim : Tendsto (fun δ : ℝ => A * δ ^ S) (𝓝[Set.Ico 0 1] 1) (𝓝 (A * 1 ^ S)) :=
      ((continuous_const.mul (continuous_pow S)).tendsto 1).mono_left nhdsWithin_le_nhds
    have hlub := (isLUB_Ico (zero_lt_one' ℝ)).isLUB_of_tendsto hmono
      ⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩ hlim
    rw [hf]
    refine hlub.2 ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact hb ⟨coverageMLE n c, by rw [hcov]; exact ⟨by positivity,
      div_le_one_of_le₀ (by linarith [(c 0).cast_nonneg (α := ℝ)]) (by positivity)⟩, δ, hδ,
      hf δ⟩

/-! ### Maximum likelihood in the independence model -/

private theorem card_filter_not_true {m : ℕ} (y : Fin m → Bool) :
    #{g | ¬ y g = true} = m - #{g | y g = true} := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun g => y g = true)
  rw [card_univ, Fintype.card_fin] at h
  omega

private theorem prod_lt_prod_of_exists_lt {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (hg : ∀ i, 0 < g i) {i₀ : ι}
    (hlt : f i₀ < g i₀) : ∏ i, f i < ∏ i, g i := by
  classical
  rw [← mul_prod_erase univ f (mem_univ i₀), ← mul_prod_erase univ g (mem_univ i₀)]
  calc f i₀ * ∏ i ∈ univ.erase i₀, f i ≤ f i₀ * ∏ i ∈ univ.erase i₀, g i :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => hf i) fun i _ => hfg i) (hf i₀)
    _ < g i₀ * ∏ i ∈ univ.erase i₀, g i := mul_lt_mul_of_pos_right hlt (prod_pos fun i _ => hg i)

/-- **The independence row likelihoods add up to one.** For any `q`, the independence-model
probabilities of the `2ⁿ` observed rows add up to `1`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Independence model". -/
theorem sum_indepRowLikelihood (q : Fin n → ℝ) :
    ∑ y : Fin n → Bool, indepRowLikelihood q y = 1 := by
  unfold indepRowLikelihood
  refine (Fintype.prod_sum fun g (b : Bool) => if b then q g else 1 - q g).symm.trans ?_
  refine prod_eq_one fun g _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- **Independence-model likelihood from alteration frequencies** (Szczurek and Beerenwinkel,
equation (4)). For a data matrix `Y` with `N` rows and gene alteration frequencies `N_g`,
the independence-model likelihood is `∏_g q_g^{N_g} (1 - q_g)^{N - N_g}`, whose logarithm is the
source's `∑_g (N_g log q_g + (N - N_g) log (1 - q_g))` when it is positive.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Independence model", equation (4). -/
theorem indepDataLikelihood_eq {N : ℕ} (q : Fin n → ℝ) (Y : Fin N → Fin n → Bool) :
    indepDataLikelihood q Y =
      ∏ g, q g ^ alterationFrequency Y g * (1 - q g) ^ (N - alterationFrequency Y g) := by
  unfold indepDataLikelihood indepRowLikelihood alterationFrequency
  rw [Finset.prod_comm]
  refine prod_congr rfl fun g _ => ?_
  rw [prod_ite_bool, card_filter_not_true]

/-- **Maximum likelihood estimates of the independence model** (Szczurek and Beerenwinkel). For
a data matrix `Y` with `N ≥ 1` rows, the alteration frequencies `q̂ g = N_g / N` (`indepMLE`)
give a positive independence-model likelihood, and every other `q` with all `q g ∈ [0, 1]` has a
strictly smaller likelihood.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Independence model". -/
theorem indep_mle {N : ℕ} (hN : 0 < N) (Y : Fin N → Fin n → Bool) :
    0 < indepDataLikelihood (indepMLE Y) Y ∧
      ∀ q : Fin n → ℝ, (∀ g, q g ∈ Set.Icc (0 : ℝ) 1) → q ≠ indepMLE Y →
        indepDataLikelihood q Y < indepDataLikelihood (indepMLE Y) Y := by
  have hfreq : ∀ g, alterationFrequency Y g ≤ N := fun g => by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun i => Y i g = true)
    rw [card_univ, Fintype.card_fin] at h
    unfold alterationFrequency
    omega
  have hqhat : ∀ g, indepMLE Y g = (alterationFrequency Y g : ℝ) /
      (alterationFrequency Y g + ((N - alterationFrequency Y g : ℕ) : ℝ)) := by
    intro g
    unfold indepMLE
    rw [Nat.cast_sub (hfreq g)]
    ring_nf
  have hab : ∀ g, 0 < alterationFrequency Y g + (N - alterationFrequency Y g) := fun g => by
    have := hfreq g
    omega
  have hpos : ∀ g, 0 < indepMLE Y g ^ alterationFrequency Y g *
      (1 - indepMLE Y g) ^ (N - alterationFrequency Y g) := fun g => by
    rw [hqhat g]
    exact kernel_pos _ _
  rw [indepDataLikelihood_eq]
  refine ⟨prod_pos fun g _ => hpos g, fun q hq hne => ?_⟩
  rw [indepDataLikelihood_eq]
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hne
  refine prod_lt_prod_of_exists_lt (fun g => ?_) (fun g => ?_) hpos (i₀ := g₀) ?_
  · have : 0 ≤ 1 - q g := by linarith [(hq g).2]
    have := (hq g).1
    positivity
  · rw [hqhat g]
    exact kernel_le (hab g) (hq g).1 (hq g).2
  · rw [hqhat g₀]
    exact kernel_lt (hab g₀) (hq g₀).1 (hq g₀).2 (by rwa [← hqhat g₀])

/-! ### Vuong's statistic -/

/-- **The pointwise log-likelihood ratios add up to the log-likelihood ratio of the data.**
When every row has positive probability under both models, `∑ᵢ ℓᵢ = log (P_ME(Y) / P_IND(Y))`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Testing for mutual exclusivity". -/
theorem sum_logLikelihoodRatio {m : ℕ} (γ δ α β : ℝ) (q : Fin n → ℝ) (Y : Fin m → Fin n → Bool)
    (hME : ∀ i, 0 < rowLikelihood γ δ α β (Y i)) (hIND : ∀ i, 0 < indepRowLikelihood q (Y i)) :
    ∑ i, logLikelihoodRatio γ δ α β q (Y i) =
      Real.log (dataLikelihood γ δ α β Y / indepDataLikelihood q Y) := by
  unfold logLikelihoodRatio dataLikelihood indepDataLikelihood
  rw [Real.log_div (prod_pos fun i _ => hME i).ne' (prod_pos fun i _ => hIND i).ne',
    Real.log_prod fun i _ => (hME i).ne', Real.log_prod fun i _ => (hIND i).ne', sum_sub_distrib]

/-- **Mutual exclusivity test statistic as a standardized likelihood ratio** (Szczurek and
Beerenwinkel, equation (5)). For a data matrix `Y` with `m` rows and `n` genes, every row of
positive probability under both models,
`V(Y) = log (P(Y | θ) / P(Y | q)) / (√m σ) - (log m / 2) (4 - n)`, where `σ` is the standard
deviation of the pointwise log-likelihood ratios; the test evaluates it at the maximum
likelihood estimates `θ = (γ̂, δ̂, α̂, β̂)` and `q = q̂`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Testing for mutual exclusivity", equation (5). -/
theorem meTestStatistic_eq {m : ℕ} (γ δ α β : ℝ) (q : Fin n → ℝ) (Y : Fin m → Fin n → Bool)
    (hME : ∀ i, 0 < rowLikelihood γ δ α β (Y i)) (hIND : ∀ i, 0 < indepRowLikelihood q (Y i)) :
    meTestStatistic γ δ α β q Y =
      Real.log (dataLikelihood γ δ α β Y / indepDataLikelihood q Y) /
          (√(m : ℝ) * stdDev (fun i => logLikelihoodRatio γ δ α β q (Y i))) -
        Real.log m / 2 * (4 - n) := by
  unfold meTestStatistic vuongStatistic
  rw [sum_logLikelihoodRatio γ δ α β q Y hME hIND, Nat.cast_ofNat]

/-- **Sign of Vuong's statistic.** For `m ≥ 1` log-likelihood ratios `ℓ` of positive standard
deviation `σ`, Vuong's statistic is positive exactly when `∑ᵢ ℓᵢ` exceeds
`√m σ (log m / 2) (kME - kIND)`; with equal parameter counts, exactly when `∑ᵢ ℓᵢ > 0`, that is,
when the first model has the larger likelihood.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and
Methods, "Testing for mutual exclusivity", equation (5). -/
theorem vuongStatistic_pos_iff {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℝ) (hσ : 0 < stdDev ℓ)
    (kME kIND : ℕ) :
    0 < vuongStatistic ℓ kME kIND ↔
      √(m : ℝ) * stdDev ℓ * (Real.log m / 2 * ((kME : ℝ) - kIND)) < ∑ i, ℓ i := by
  have hs : 0 < √(m : ℝ) * stdDev ℓ := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hm)) hσ
  unfold vuongStatistic
  rw [sub_pos, lt_div_iff₀ hs, mul_comm]

end Domains.Biology.CancerGenomics.MutualExclusivity
