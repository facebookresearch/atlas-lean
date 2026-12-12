/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Permutation
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Risk-carrying fraction of de novo variants and the number of risk genes

In a de novo variant burden study, cases carry background variants at the control rate together
with risk-carrying variants, and controls carry background variants only. The excess rate gives
the fraction of case variants that carry risk (`riskFraction`), and the number of risk genes is
estimated from the observed recurrences by maximizing the probability that a simulated
allocation of that fraction over a candidate set of risk genes reproduces them
(`IsRecurrenceMLE`).
-/

namespace Domains.Biology.StatisticalGenetics.DeNovoRiskGeneCount

/-- **Risk-carrying fraction of de novo variants.** With $M_1$ the mean number of de novo
damaging variants per case proband and $M_2$ the mean per control, measured in the same callable
region, the expected fraction of case variants that carry risk is
$$E = \frac{M_1 - M_2}{M_1}.$$
Lean's convention $x / 0 = 0$ gives $0$ when $M_1 = 0$.

The formula assumes that each case variant is either a background variant, arising at the control
rate, or a risk-carrying one, and that controls carry background variants only. The study
restricts both groups to the same consensus region, so that the two rates are comparable.

Source: S. Wang, J. D. Mandell, Y. Kumar et al., "De novo sequence and copy number variants are
strongly associated with Tourette disorder and implicate cell polarity in pathogenesis",
*Cell Reports* 24 (2018), https://doi.org/10.1016/j.celrep.2018.08.082, STAR Methods,
"Estimation of Total TD risk Genes by MLE". -/
@[expose] public noncomputable def riskFraction (M₁ M₂ : ℝ) : ℝ :=
  (M₁ - M₂) / M₁

/-- **Risk-carrying fraction from variant counts.** With $v_1$ damaging de novo variants in $p_1$
case probands and $v_2$ in $p_2$ controls, the mean rates are $M_1 = v_1 / p_1$ and
$M_2 = v_2 / p_2$, and the risk-carrying fraction is `riskFraction (v₁ / p₁) (v₂ / p₂)`.

Source: S. Wang, J. D. Mandell, Y. Kumar et al., "De novo sequence and copy number variants are
strongly associated with Tourette disorder and implicate cell polarity in pathogenesis",
*Cell Reports* 24 (2018), https://doi.org/10.1016/j.celrep.2018.08.082, STAR Methods,
"Estimation of Total TD risk Genes by MLE". -/
@[expose] public noncomputable def riskFractionOfCounts (v₁ p₁ v₂ p₂ : ℝ) : ℝ :=
  riskFraction (v₁ / p₁) (v₂ / p₂)

variable {γ : Type} [Fintype γ] [DecidableEq γ]

/-- The probability of drawing the genes of a list, in that order, without replacement and in
proportion to the mutation probabilities $\mu$: each gene is drawn with its probability among
those not yet drawn, so the list $g_1, \dots, g_m$ has probability
$\prod_i \mu(g_i) / \bigl(1 - \sum_{j < i} \mu(g_j)\bigr)$, written here by renormalizing $\mu$
after each draw. -/
@[expose] public noncomputable def orderedDrawProb (μ : γ → ℝ) : List γ → ℝ
  | [] => 1
  | g :: t => μ g * orderedDrawProb (fun h => if h = g then 0 else μ h / (1 - μ g)) t

/-- The probability that the set $S$ of genes is drawn, without replacement and in proportion to
the mutation probabilities: the sum of `orderedDrawProb` over the orders in which its genes can
be drawn.

Source: S. Wang, J. D. Mandell, Y. Kumar et al., "De novo sequence and copy number variants are
strongly associated with Tourette disorder and implicate cell polarity in pathogenesis",
*Cell Reports* 24 (2018), https://doi.org/10.1016/j.celrep.2018.08.082, STAR Methods,
"Estimation of Total TD risk Genes by MLE" ("selected a certain number of risk genes … weighted
by their respective mutation probability"). -/
@[expose] public noncomputable def riskSetProb (μ : γ → ℝ) (S : Finset γ) : ℝ :=
  (S.toList.permutations.map (orderedDrawProb μ)).sum

/-- The probability of an assignment $f$ of the $n$ variants to genes, given the risk-gene set
$S$ and $k$ risk-carrying variants: the variants $i < k$ fall in $S$ and the others outside $S$,
each in proportion to the mutation probabilities within its part. The probability is $0$ for any
other assignment. -/
@[expose] public noncomputable def assignProb (μ : γ → ℝ) (S : Finset γ) (n k : ℕ)
    (f : Fin n → γ) : ℝ :=
  ∏ i : Fin n, if (i : ℕ) < k then
      (if f i ∈ S then μ (f i) / ∑ g ∈ S, μ g else 0)
    else
      (if f i ∈ S then 0 else μ (f i) / ∑ g ∈ Finset.univ \ S, μ g)

/-- The recurrence pattern of an assignment: the number of genes hit exactly $k$ times.

Source: S. Wang, J. D. Mandell, Y. Kumar et al., "De novo sequence and copy number variants are
strongly associated with Tourette disorder and implicate cell polarity in pathogenesis",
*Cell Reports* 24 (2018), https://doi.org/10.1016/j.celrep.2018.08.082, STAR Methods,
"Estimation of Total TD risk Genes by MLE" (the recurrent mutation counts compared in each
iteration). -/
@[expose] public noncomputable def recurrencePattern {n : ℕ} (f : Fin n → γ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun g => (Finset.univ.filter fun i : Fin n => f i = g).card = k).card

open Classical in
/-- **Agreement probability of the recurrence simulation.** For a candidate number $G$ of risk
genes, the probability that the simulation reproduces the observed recurrences: draw a set $S$ of
$G$ genes without replacement in proportion to the mutation probabilities $\mu$
(`riskSetProb`), assign $k$ of the $n$ variants to genes of $S$ and the rest outside $S$, each in
proportion to $\mu$ (`assignProb`), and ask that the recurrence pattern (`recurrencePattern`)
equal $\mathrm{obs}$ at every multiplicity $2 \le j \le n$.

Source: S. Wang, J. D. Mandell, Y. Kumar et al., "De novo sequence and copy number variants are
strongly associated with Tourette disorder and implicate cell polarity in pathogenesis",
*Cell Reports* 24 (2018), https://doi.org/10.1016/j.celrep.2018.08.082, STAR Methods,
"Estimation of Total TD risk Genes by MLE". -/
@[expose] public noncomputable def agreementProb (μ : γ → ℝ) (n k : ℕ) (obs : ℕ → ℕ) (G : ℕ) :
    ℝ :=
  ∑ S ∈ Finset.univ.powersetCard G, riskSetProb μ S *
    ∑ f : Fin n → γ, if ∀ j ∈ Finset.Icc 2 n, recurrencePattern f j = obs j then
      assignProb μ S n k f else 0

/-- **Recurrence estimator of the number of risk genes.** Let $\gamma$ be the genes, with
mutation probabilities $\mu$ positive and summing to $1$, let $n$ be the number of observed case
variants, $E \in [0, 1]$ the risk-carrying fraction (`riskFraction`), and $\mathrm{obs}$ the
observed recurrence pattern, so that $\mathrm{obs}(j)$ genes carry exactly $j$ variants. Put
$k = \lfloor E n \rfloor$, the number of variants allocated to the risk genes.

`IsRecurrenceMLE μ n E obs Ĝ` says that $\hat G$ maximizes the agreement probability
`agreementProb μ n k obs` over the candidate range $1 \le G \le |\gamma|$: $1 \le \hat G$,
$\hat G \le |\gamma|$, and `agreementProb μ n k obs G ≤ agreementProb μ n k obs Ĝ` for every $G$
in that range.

The source maximizes the Monte Carlo frequency of agreement over 50,000 simulations for each
candidate $G$ from 1 to 2,500; this predicate states what those frequencies estimate, not the
simulation.

Source: S. Wang, J. D. Mandell, Y. Kumar et al., "De novo sequence and copy number variants are
strongly associated with Tourette disorder and implicate cell polarity in pathogenesis",
*Cell Reports* 24 (2018), https://doi.org/10.1016/j.celrep.2018.08.082, STAR Methods,
"Estimation of Total TD risk Genes by MLE"; J. Homsy, S. Zaidi, Y. Shen et al., "De novo
mutations in congenital heart disease with neurodevelopmental and other congenital anomalies",
*Science* 350 (2015), 1262–1266, https://doi.org/10.1126/science.aac9396. -/
@[expose] public def IsRecurrenceMLE (μ : γ → ℝ) (n : ℕ) (E : ℝ) (obs : ℕ → ℕ) (Ĝ : ℕ) : Prop :=
  (∀ g, 0 < μ g) ∧ ∑ g, μ g = 1 ∧ E ∈ Set.Icc (0 : ℝ) 1 ∧
    1 ≤ Ĝ ∧ Ĝ ≤ Fintype.card γ ∧
    ∀ G, 1 ≤ G → G ≤ Fintype.card γ →
      agreementProb μ n ⌊E * n⌋₊ obs G ≤ agreementProb μ n ⌊E * n⌋₊ obs Ĝ

end Domains.Biology.StatisticalGenetics.DeNovoRiskGeneCount
