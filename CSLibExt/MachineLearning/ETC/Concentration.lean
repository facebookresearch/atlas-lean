/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound

/-!
# Concentration for explore-then-commit

The analysis of explore-then-commit (ETC) compares the empirical means of two arms after `m`
rewards of each. This module bounds, under the law of the reward stacks of a stochastic bandit
whose rewards are `1`-subgaussian, the probability that the mean of the first `m` entries of the
stack of an arm `a` is at most that of an arm `i` with `μ_i ≤ μ_a`.

## Main statements

* `measureReal_empMean_le_empMean_le_exp`: this probability is at most `exp (-m Δ² / 4)`, where
  `Δ = μ_a - μ_i`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  DOI 10.1017/9781108571401; free online edition by the authors,
  <https://tor-lattimore.com/downloads/book/book.pdf>: Section 6.1, Theorem 6.1 (p. 92) and
  equation (6.3) in its proof (p. 93), page numbers of the free online edition.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.UCB
open scoped NNReal

namespace Cslib.MachineLearning.ETC

variable {k : ℕ} {ν : StochasticBandit k}

/-- **Comparison of the empirical means of two arms in explore-then-commit.** Let
$\nu = (P_1, \dots, P_k)$ be a stochastic $k$-armed bandit (`StochasticBandit`) whose reward laws
are $1$-subgaussian: for every arm $j$, the centred reward $x \mapsto x - \mu_j$, where $\mu_j$ is
the mean (`StochasticBandit.mean`) of arm $j$, has a sub-Gaussian moment-generating function
(`HasSubgaussianMGF`) with parameter $1$ under $P_j$. Let the reward stacks
$(X_{s,j})_{s \ge 1,\, 1 \le j \le k}$ be independent with $X_{s,j} \sim P_j$, that is, drawn from
the product law $\bigotimes_{s \ge 1} \bigotimes_{j=1}^k P_j$, and for $m \ge 0$ let
$\hat\mu_j(m) = (X_{1,j} + \dots + X_{m,j}) / m$ be the mean of the first $m$ entries of the
stack of arm $j$ (`UCB.empMean`), with $\hat\mu_j(0) = 0$. Then for all arms $a$ and $i$ such
that $\Delta = \mu_a - \mu_i \ge 0$ and every $m \ge 0$,

$$\mathbb{P}\big(\hat\mu_a(m) \le \hat\mu_i(m)\big) \le \exp\!\Big(-\frac{m \Delta^2}{4}\Big).$$

The source states the bound for $1 \le m \le n / k$, where $n$ is the horizon, an optimal arm
$a$ (its arm $1$) and the empirical means of the rewards that ETC receives from the two arms in
its $m k$ exploration rounds, and writes the event as
$\hat\mu_i - \mu_i - (\hat\mu_a - \mu_a) \ge \Delta$; it is proved here for the means of the
first $m$ entries of the two arms' reward stacks, for all arms $a$ and $i$ with
$\mu_i \le \mu_a$, $a = i$ included, and for every $m \ge 0$. In Lean, the arms
are `Fin k`, the source's arm $j$ being `j - 1`, a stack is `x : ℕ → Fin k → ℝ` with `x s j` the
entry $X_{s+1, j+1}$, the law of the stacks is `Measure.infinitePi fun _ ↦ Measure.pi ν.law`, the
probability is `Measure.real`, and $\hat\mu_j(0) = 0$ is Lean's `0 / 0 = 0`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; free online edition by the authors,
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1: Theorem 6.1 (p. 92) and
equation (6.3) in its proof (p. 93), page numbers of the free online edition (states the bound
for a $1$-subgaussian bandit, an optimal arm $a$ and $1 \le m \le n / k$). -/
theorem measureReal_empMean_le_empMean_le_exp
    (hν : ∀ j, HasSubgaussianMGF (fun x ↦ x - ν.mean j) 1 (ν.law j)) {a i : Fin k}
    (hΔ : 0 ≤ ν.mean a - ν.mean i) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s i) m} ≤
      exp (-(m : ℝ) * (ν.mean a - ν.mean i) ^ 2 / 4) := by
  set Δ := ν.mean a - ν.mean i with hΔdef
  by_cases hdeg : a = i ∨ m = 0
  · have h1 : exp (-(m : ℝ) * Δ ^ 2 / 4) = 1 := by
      rcases hdeg with rfl | rfl <;> simp [hΔdef]
    rw [h1]
    exact measureReal_le_one
  obtain ⟨hai, hm0⟩ : a ≠ i ∧ m ≠ 0 := not_or.1 hdeg
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  -- The `2m` cells `(s, a)` and `(s, i)`, `s < m`, with the signed centred entries.
  set S : Finset (ℕ × Fin k) := range m ×ˢ {a, i} with hS
  set g : (p : ℕ × Fin k) → ℝ → ℝ := fun p ↦
    if p.2 = i then fun r ↦ r - ν.mean p.2 else fun r ↦ ν.mean p.2 - r with hg
  have hgm : ∀ p, Measurable (g p) := fun p ↦ by
    simp only [hg]
    split_ifs
    · exact measurable_id.sub_const _
    · exact measurable_const.sub measurable_id
  have hind : iIndepFun (fun (p : ℕ × Fin k) (x : ℕ → Fin k → ℝ) ↦ g p (x p.1 p.2))
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) :=
    (iIndepFun_stack ν).comp g hgm
  have hsub : ∀ p ∈ S, HasSubgaussianMGF (fun x : ℕ → Fin k → ℝ ↦ g p (x p.1 p.2))
      ((fun _ ↦ (1 : ℝ≥0)) p) (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
    intro p _
    by_cases h : p.2 = i
    · simpa [hg, h] using hasSubgaussianMGF_entry_sub hν p.1 i
    · simpa [hg, h] using hasSubgaussianMGF_sub_entry hν p.1 p.2
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub
    (mul_nonneg hm.le hΔ)
  have hsum : ∀ x : ℕ → Fin k → ℝ, ∑ p ∈ S, g p (x p.1 p.2) =
      ∑ s ∈ range m, ((ν.mean a - x s a) + (x s i - ν.mean i)) := by
    intro x
    rw [hS, sum_product]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_pair hai]
    simp [hg, hai]
  have hsubset : {x : ℕ → Fin k → ℝ | empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s i) m} ⊆
      {x | (m : ℝ) * Δ ≤ ∑ p ∈ S, g p (x p.1 p.2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, empMean] at hx ⊢
    have hx' := (div_le_div_iff_of_pos_right hm).1 hx
    rw [hsum x, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul, hΔdef]
    linarith
  refine (measureReal_mono hsubset).trans (htail.trans_eq ?_)
  congr 1
  rw [sum_const, hS, card_product, card_range, card_pair hai]
  push_cast
  field_simp
  ring

end Cslib.MachineLearning.ETC
