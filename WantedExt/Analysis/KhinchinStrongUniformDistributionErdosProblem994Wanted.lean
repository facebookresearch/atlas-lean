/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Khinchin's conjecture on strong uniform distribution (Erdős Problem 994)

Erdős Problem 994: let `E ⊆ (0, 1)` be a measurable subset with Lebesgue measure `λ(E)`. Is it true
that, for almost all `α`, `lim_{n → ∞} (1/n) ∑_{1 ≤ k ≤ n} 1_{{kα} ∈ E} = λ(E)` for all `E`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

namespace MathlibExt.Analysis.KhinchinStrongUniformDistributionErdosProblem994Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #994, https://www.erdosproblems.com/994 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30007115 (`EP-994`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Khinchin's conjecture fixes `E` first: with 'for almost every `α`, for all `E`' the statement fails
trivially, by removing the countable orbit `{{kα} : k ≥ 1}` from `(0, 1)`. Measurable means Lebesgue
measurable (`NullMeasurableSet E volume`) and `{kα}` is `Int.fract (k α)`. Compared with the
formal-conjectures statement `ErdosProblems/994.lean` (`erdos_994`, same quantifier order over Borel
sets; its refutation implies this one; no code imported).
-/

open MeasureTheory

/-- Erdős Problem 994 (Khinchin's conjecture): for every Lebesgue measurable `E ⊆ (0, 1)`, for
almost every `α`, `(1/n) #{k ≤ n : {kα} ∈ E} → λ(E)`. -/
def khinchinStrongUniformDistribution : Prop :=
  ∀ E : Set ℝ, NullMeasurableSet E volume → E ⊆ Set.Ioo 0 1 →
    ∀ᵐ (α : ℝ) ∂volume, Filter.Tendsto
      (fun n : ℕ => ({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ Int.fract ((k : ℝ) * α) ∈ E}.ncard : ℝ) / n)
      Filter.atTop (nhds (volume E).toReal)

/--
**Negation of Khinchin's conjecture on strong uniform distribution, as a statement.**
This is the statement that there is a Lebesgue measurable set $E \subseteq (0, 1)$ for which it is
not true that, for almost every $\alpha$,
$\frac1n \#\{1 \le k \le n : \{k\alpha\} \in E\} \to \lambda(E)$ as $n \to \infty$, where
$\lambda(E)$ is the Lebesgue measure of $E$ and $\{k\alpha\}$ the fractional part of $k\alpha$.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #994: "Let $E\subseteq (0,1)$ be a meaurable
subset with Lebesgue measure $\lambda(E)$. Is it true that, for almost all $\alpha$,
$\lim_{n\to \infty}\frac{1}{n}\sum_{1\leq k\leq n}1_{\{k\alpha \}\in E}=\lambda(E)$ for all $E$?" "A
conjecture of Khintchine [Kh23]." "In fact this is false, and was disproved by Marstrand [Ma70]."
The Erdős problem database, entry 994, records "Marstrand’s negative answer in the fixed-set
quantifier order: one Borel set fails for almost every parameter alpha".

Source: T. F. Bloom, *Erdős Problems*, Problem #994, <https://www.erdosproblems.com/994>; J. M.
Marstrand, On Khinchin's conjecture about strong uniform distribution, Proc. London Math. Soc. (3)
21 (1970), 540–556, as stated in K. Chan and R. Nair, Problems in strong uniform distribution, §1,
Theorem 2, p. 2 (a $G_\delta$ set $B \subseteq [0, 1)$ whose upper and lower averages are $1$ and
$0$ almost everywhere), <https://livrepository.liverpool.ac.uk/2018939/1/SUDSurvey.pdf>;
teorth/erdosproblems, data/problems.yaml at commit 5b5a9d2e7a22f04d66590a1a666d89fa15043d7c, entry
994, formal_status.note.
-/
public theorem_wanted khinchinStrongUniformDistribution_refuted :
    ¬ khinchinStrongUniformDistribution

end MathlibExt.Analysis.KhinchinStrongUniformDistributionErdosProblem994Wanted
