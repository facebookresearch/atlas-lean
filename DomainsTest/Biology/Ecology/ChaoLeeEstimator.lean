/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ChaoLeeEstimator
import Mathlib.Tactic.NormNum

/-!
# Tests for the Chao–Lee estimator

The reconciled estimate for $N = 3$, $n = 10$, $n_1 = 2$ and $\lambda = 1/2$; the all-singleton
case for $N = n = n_1 = 5$ and $\lambda = 1$; the squared coefficient of variation of four equal
proportions; and the posterior mean and second moment for two species with counts $1$ and $0$ under
the prior $\mathrm{Dir}(1, 1)$.
-/

namespace DomainsTest.Biology.Ecology.ChaoLeeEstimator

open Domains.Biology.Ecology.ChaoLeeEstimator MeasureTheory ProbabilityTheory

/-- For $N = 3$, $n = 10$, $n_1 = 2$ and $\lambda = 1/2$, the add-$\lambda$ and Turing–Good
estimates of the unseen mass agree at $T = 35/4$, which is the Chao–Lee estimator with
$\gamma^2 = 2$. -/
theorem reconciled_example :
    addLambdaUnseen 3 10 (1 / 2) (35 / 4) = turingGood 10 2 ∧ chaoLee 3 10 2 2 = 35 / 4 := by
  have h := (addLambdaUnseen_eq_turingGood_iff (N := 3) (n := 10) (n₁ := 2) (lam := 1 / 2)
    (by norm_num) (by norm_num)).1 (by norm_num)
  have hT : (10 : ℝ) * (3 + 2 / (1 / 2)) / (10 - 2) = 35 / 4 := by norm_num
  refine ⟨?_, ?_⟩
  · have hex := h.2.2.1 (by norm_num)
    rwa [hT] at hex
  · have hcl := h.2.2.2.2.1
    norm_num at hcl
    rw [← hcl]

/-- For $N = -1$, $n = 1$, $n_1 = 0$ and $\lambda = 1$, where $N\lambda + n = 0$, the reconciled
value $\widehat T_\lambda = -1$ lies outside the domain $T\lambda + n \ne 0$: no $T$ in that domain
makes the add-$\lambda$ estimate of the unseen mass equal to the Turing–Good estimate $0$. -/
theorem excluded_example (T : ℝ) (hT : T + 1 ≠ 0) :
    addLambdaUnseen (-1) 1 1 T ≠ turingGood 1 0 := by
  have h := (addLambdaUnseen_eq_turingGood_iff (N := -1) (n := 1) (n₁ := 0) (lam := 1)
    one_pos one_pos).1 one_pos
  intro hU
  have hT' := (h.1 T (by rwa [mul_one])).1 hU
  apply hT
  rw [hT']
  norm_num

/-- For $N = n = n_1 = 5$ and $\lambda = 1$ (every observed species a singleton), no real $T$ makes
the add-$\lambda$ estimate of the unseen mass equal to the Turing–Good estimate $1$. -/
theorem allSingleton_example (T : ℝ) : addLambdaUnseen 5 5 1 T ≠ turingGood 5 5 :=
  ((addLambdaUnseen_eq_turingGood_iff (N := 5) (n := 5) (n₁ := 5) (lam := 1) one_pos
    (by norm_num)).2 rfl (by norm_num)).2.1 T

/-- Four equal proportions $1/4$ have squared coefficient of variation $0$. -/
theorem uniform_coefficientOfVariation :
    ((∑ _k : Fin 4, ((1 / 4 : ℝ) - 1 / ((4 : ℕ) : ℝ)) ^ 2) / ((4 : ℕ) : ℝ)) /
      (1 / ((4 : ℕ) : ℝ)) ^ 2 = 0 := by
  have h := sq_coefficientOfVariation (T := 4) (by norm_num) (fun _ => (1 / 4 : ℝ))
    (by norm_num)
  beta_reduce at h
  rw [h]
  norm_num

/-- For two species with counts $1$ and $0$ and the prior $\mathrm{Dir}(1, 1)$, the posterior
$\mathrm{Dir}(2, 1)$ has mean $2/3$ and second moment $1/2$ in the first coordinate. -/
theorem posterior_example :
    ∫ θ, θ 0 ∂dirichletMeasure (fun i => (1 : ℝ) + (![1, 0] i : ℕ)) = 2 / 3 ∧
      ∫ θ, θ 0 ^ 2 ∂dirichletMeasure (fun i => (1 : ℝ) + (![1, 0] i : ℕ)) = 1 / 2 := by
  have h := dirichlet_posterior (K := 1) ![1, 0] one_pos
  refine ⟨?_, ?_⟩
  · rw [h.2.1 0]
    norm_num [Fin.sum_univ_succ]
  · rw [h.2.2.2.1 0]
    norm_num [Fin.sum_univ_succ]

end DomainsTest.Biology.Ecology.ChaoLeeEstimator
