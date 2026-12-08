/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-!
# Bayesian information criterion and integrated completed likelihood

For a fitted model with log-likelihood `ℓ` at the estimate, a parameter space of dimension `d`
and `n` observations, the Bayesian information criterion on the log-likelihood scale is
`BIC = ℓ - (d / 2) log n`. For a clustering model with membership probabilities `t i k` of
observation `i` in component `k`, the classification entropy is
`E(t) = -∑ᵢ ∑ₖ t i k log t i k`, where terms with `t i k = 0` count as `0`, and the integrated
completed likelihood criterion in its BIC form is `ICL = BIC - E(t)`. PPanGGOLiN (Gautreau et
al., PLoS Comput. Biol. 16(3), e1007732, 2020) computes these criteria for its multivariate
Bernoulli mixture to choose the number of partitions.

## Main definitions

* `bic ℓ d n`: the Bayesian information criterion `ℓ - (d / 2) log n`.
* `classificationEntropy t`: the classification entropy `∑ᵢ ∑ₖ -t i k log t i k`.
* `icl ℓ d n t`: the integrated completed likelihood criterion
  `bic ℓ d n - classificationEntropy t`.

## Main results

* `icl_eq_bic_add_sum_mul_log`: `icl ℓ d n t = bic ℓ d n + ∑ᵢ ∑ₖ t i k log t i k`.
* `classificationEntropy_nonneg` and `icl_le_bic`: if every `t i k` lies in `[0, 1]`, then the
  classification entropy is nonnegative and `icl ℓ d n t ≤ bic ℓ d n`.
* `classificationEntropy_eq_zero_iff` and `icl_eq_bic_iff`: if every `t i k` lies in `[0, 1]`,
  then equality holds exactly when every `t i k` is `0` or `1`.
-/

@[expose] public section

open Real

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ]

/-- **Bayesian information criterion.** For a log-likelihood value `ℓ`, a parameter-space
dimension `d` and a number `n` of observations, this is `ℓ - (d / 2) log n` (log-likelihood
scale; `Real.log 0 = 0`).

Source: G. Gautreau, A. Bazin, M. Gachet, et al., "PPanGGOLiN: depicting microbial diversity via
a partitioned pangenome graph", PLoS Comput. Biol. 16(3) (2020), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)", definition of `BIC(K)`. -/
noncomputable def bic (ℓ : ℝ) (d n : ℕ) : ℝ :=
  ℓ - (d : ℝ) / 2 * log n

/-- **Classification entropy of membership probabilities.** For membership probabilities
`t : Fin n → κ → ℝ` of `n` observations in the components of a finite set `κ`, this is
`∑ i, ∑ k, -t i k * log (t i k)`, written with `Real.negMulLog`; a term with `t i k = 0` is `0`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)" (the entropy of the posterior membership
probabilities `p(z_i | X, θ̂, k)`). -/
noncomputable def classificationEntropy {n : ℕ} (t : Fin n → κ → ℝ) : ℝ :=
  ∑ i, ∑ k, negMulLog (t i k)

/-- **Integrated completed likelihood criterion.** For a log-likelihood value `ℓ`, a
parameter-space dimension `d`, a number `n` of observations and membership probabilities
`t : Fin n → κ → ℝ`, this is `bic ℓ d n - classificationEntropy t`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)" (ICL as BIC penalized by the entropy of the
membership probabilities). -/
noncomputable def icl (ℓ : ℝ) (d n : ℕ) (t : Fin n → κ → ℝ) : ℝ :=
  bic ℓ d n - classificationEntropy t

/-- **ICL as BIC plus the sum of `t log t`.** For a log-likelihood value `ℓ`, a dimension `d`,
a number `n` of observations and membership probabilities `t : Fin n → κ → ℝ`,
`icl ℓ d n t = bic ℓ d n + ∑ i, ∑ k, t i k * log (t i k)`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
theorem icl_eq_bic_add_sum_mul_log (ℓ : ℝ) (d n : ℕ) (t : Fin n → κ → ℝ) :
    icl ℓ d n t = bic ℓ d n + ∑ i, ∑ k, t i k * log (t i k) := by
  simp only [icl, classificationEntropy, negMulLog, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add]

/-- **The classification entropy is nonnegative.** For membership probabilities
`t : Fin n → κ → ℝ` with `0 ≤ t i k ≤ 1` for all `i` and `k`, `0 ≤ classificationEntropy t`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
theorem classificationEntropy_nonneg {n : ℕ} {t : Fin n → κ → ℝ} (h0 : ∀ i k, 0 ≤ t i k)
    (h1 : ∀ i k, t i k ≤ 1) : 0 ≤ classificationEntropy t :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => negMulLog_nonneg (h0 i k) (h1 i k)

/-- **ICL is at most BIC.** For a log-likelihood value `ℓ`, a dimension `d`, a number `n` of
observations and membership probabilities `t : Fin n → κ → ℝ` with `0 ≤ t i k ≤ 1` for all `i`
and `k`, `icl ℓ d n t ≤ bic ℓ d n`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)" (ICL as BIC penalized by the entropy). -/
theorem icl_le_bic (ℓ : ℝ) (d n : ℕ) {t : Fin n → κ → ℝ} (h0 : ∀ i k, 0 ≤ t i k)
    (h1 : ∀ i k, t i k ≤ 1) : icl ℓ d n t ≤ bic ℓ d n := by
  have := classificationEntropy_nonneg h0 h1
  rw [icl]
  linarith

private theorem negMulLog_eq_zero_iff_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    negMulLog x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [negMulLog, neg_mul, neg_eq_zero, mul_eq_zero, log_eq_zero]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

/-- **Zero classification entropy means hard assignments.** For membership probabilities
`t : Fin n → κ → ℝ` with `0 ≤ t i k ≤ 1` for all `i` and `k`, `classificationEntropy t = 0` if
and only if every `t i k` is `0` or `1`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
theorem classificationEntropy_eq_zero_iff {n : ℕ} {t : Fin n → κ → ℝ} (h0 : ∀ i k, 0 ≤ t i k)
    (h1 : ∀ i k, t i k ≤ 1) :
    classificationEntropy t = 0 ↔ ∀ i k, t i k = 0 ∨ t i k = 1 := by
  rw [classificationEntropy, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => negMulLog_nonneg (h0 i k) (h1 i k)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => negMulLog_nonneg (h0 i k) (h1 i k)]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun k => negMulLog_eq_zero_iff_of_nonneg (h0 i k)

/-- **ICL equals BIC exactly for hard assignments.** For a log-likelihood value `ℓ`, a dimension
`d`, a number `n` of observations and membership probabilities `t : Fin n → κ → ℝ` with
`0 ≤ t i k ≤ 1` for all `i` and `k`, `icl ℓ d n t = bic ℓ d n` if and only if every `t i k` is
`0` or `1`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
theorem icl_eq_bic_iff (ℓ : ℝ) (d n : ℕ) {t : Fin n → κ → ℝ} (h0 : ∀ i k, 0 ≤ t i k)
    (h1 : ∀ i k, t i k ≤ 1) :
    icl ℓ d n t = bic ℓ d n ↔ ∀ i k, t i k = 0 ∨ t i k = 1 := by
  rw [← classificationEntropy_eq_zero_iff h0 h1, icl]
  constructor <;> intro h <;> linarith

end ProbabilityTheory
