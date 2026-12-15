/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import MathlibExt.GameTheory.FairDivision.NashSocialWelfareApproximationRatio

/-!
# Value-query approximation of Nash social welfare for submodular valuations

Agents `Fin n`, at least one, have valuations `v i : Finset (Fin m) → ℝ` on the sets of goods
`Fin m`, each monotone, submodular (`IsSubmodular`) and zero on the empty set. An algorithm reads
them only through value queries. A deterministic algorithm is an adaptive program
`OracleComp (Fin n × Finset (Fin m)) ℝ (Fin m → Fin n)` run against the oracle
`Function.uncurry v`, which answers the query `(i, S)` by `v i S`; a randomized algorithm is a
probability distribution (`PMF`) over such programs. Welfare is `bundleNashSocialWelfare`, and
an output is compared with every allocation of all goods, as in the bundle-model condition of
`nashSocialWelfareApproximationRatio`. That predicate is not applied itself: it ranges over all
monotone nonnegative valuations and hands the algorithm the valuations themselves, so it bounds
no queries.

The statements bound the number of value queries by a polynomial in `n + m`. Computation between
queries is not counted, so they bound no running time.

## References

* [W. Li, J. Vondrák, *A constant-factor approximation algorithm for Nash social welfare with
  submodular valuations*, FOCS 2021 (arXiv:2103.10536v2, Theorem 1 and the sentence after it;
  the constant success probability is Lemma 5 and Corollary 7, used in the proof of
  Theorem 1)][li2021nashsubmodular]
* [J. Garg, E. Husić, W. Li, L. A. Végh, J. Vondrák, *Approximating Nash Social Welfare by
  Matching and Local Search*, STOC 2023 (arXiv:2211.03883v2, Theorem 1.1, symmetric
  instances)][garg2023nashmatching]
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

open Cslib.Algorithms.Lean.MaxNTimesCoverage (IsSubmodular)
open Cslib.Crypto.Framework (OracleComp)
open scoped ENNReal

/-- **Randomized value-query 380-approximation of submodular Nash social welfare.**
There exist a family `alg` of randomized algorithms, a polynomial $p$ with natural-number
coefficients and a constant $\delta > 0$ such that the following holds for every number $n \ge 1$
of agents, every number $m \ge 0$ of goods and all valuations $v_1, \dots, v_n$ on the sets of
goods that are monotone ($v_i(S) \le v_i(T)$ whenever $S \subseteq T$), submodular
($v_i(T \cup \{x\}) - v_i(T) \le v_i(S \cup \{x\}) - v_i(S)$ whenever $S \subseteq T$ and
$x \notin T$, as in `IsSubmodular`) and zero on the empty set, so that every value is
nonnegative. The algorithm `alg n m` is a probability distribution (`PMF`), the same for all
valuations, over deterministic adaptive programs: a program asks queries $(i, S)$, each answered
by $v_i(S)$, chooses each query as a function of the earlier answers, and outputs an allocation
of all goods. Every program in the support of `alg n m` asks at most $p(n + m)$ queries, and
with probability at least $\delta$ the program drawn outputs an allocation $X$ with
$\mathrm{NSW}(Y) \le 380 \, \mathrm{NSW}(X)$ for every allocation $Y$ of all goods. Here an
allocation of all goods gives each good to exactly one agent, $Y_i$ is the set of goods that $Y$
gives agent $i$, and $\mathrm{NSW}(Y) = \bigl(\prod_i v_i(Y_i)\bigr)^{1/n}$ is
`bundleNashSocialWelfare`. Computation between queries is not counted, so the statement bounds
no running time.

Source: [W. Li, J. Vondrák, *A constant-factor approximation algorithm for Nash social welfare
with submodular valuations*, FOCS 2021 (arXiv:2103.10536v2, Theorem 1 and the sentence after it;
the constant success probability is Lemma 5 and Corollary 7, used in the proof of
Theorem 1)][li2021nashsubmodular]. -/
public theorem_wanted exists_submodular_bundleNashSocialWelfare_approx_380 :
    ∃ (alg : (n : ℕ) → [NeZero n] → (m : ℕ) →
        PMF (OracleComp (Fin n × Finset (Fin m)) ℝ (Fin m → Fin n)))
      (p : Polynomial ℕ) (δ : ℝ≥0∞), 0 < δ ∧
      ∀ (n : ℕ) [NeZero n] (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ),
        (∀ i, Monotone (v i)) → (∀ i, IsSubmodular (v i)) → (∀ i, v i ∅ = 0) →
        (∀ c ∈ (alg n m).support,
          (c.queries (Function.uncurry v)).length ≤ p.eval (n + m)) ∧
        δ ≤ (alg n m).toOuterMeasure {c | ∀ Y : Fin m → Fin n,
          bundleNashSocialWelfare v Y ≤
            380 * bundleNashSocialWelfare v (c.run (Function.uncurry v))}

/-- **Deterministic value-query (4 + ε)-approximation of submodular Nash social welfare.**
For every real $\varepsilon > 0$ there exist a family `alg` of deterministic algorithms and a
polynomial $p$ with natural-number coefficients, both depending on $\varepsilon$, such that the
following holds for every number $n \ge 1$ of agents, every number $m \ge 0$ of goods and all
valuations $v_1, \dots, v_n$ on the sets of goods that are monotone ($v_i(S) \le v_i(T)$
whenever $S \subseteq T$), submodular
($v_i(T \cup \{x\}) - v_i(T) \le v_i(S \cup \{x\}) - v_i(S)$ whenever $S \subseteq T$ and
$x \notin T$, as in `IsSubmodular`) and zero on the empty set, so that every value is
nonnegative. The algorithm `alg n m` is a deterministic adaptive program: it asks queries
$(i, S)$, each answered by $v_i(S)$, chooses each query as a function of the earlier answers,
and outputs an allocation $X$ of all goods. It asks at most $p(n + m)$ queries, and
$\mathrm{NSW}(Y) \le (4 + \varepsilon) \, \mathrm{NSW}(X)$ for every allocation $Y$ of all
goods. Here an allocation of all goods gives each good to exactly one agent, $Y_i$ is the set of
goods that $Y$ gives agent $i$, and $\mathrm{NSW}(Y) = \bigl(\prod_i v_i(Y_i)\bigr)^{1/n}$ is
`bundleNashSocialWelfare`. Computation between queries is not counted, so the statement bounds
no running time.

Source: [J. Garg, E. Husić, W. Li, L. A. Végh, J. Vondrák, *Approximating Nash Social Welfare by
Matching and Local Search*, STOC 2023 (arXiv:2211.03883v2, Theorem 1.1, symmetric
instances)][garg2023nashmatching]. -/
public theorem_wanted exists_submodular_bundleNashSocialWelfare_approx_four_add :
    ∀ ε : ℝ, 0 < ε → ∃ (alg : (n : ℕ) → [NeZero n] → (m : ℕ) →
        OracleComp (Fin n × Finset (Fin m)) ℝ (Fin m → Fin n)) (p : Polynomial ℕ),
      ∀ (n : ℕ) [NeZero n] (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ),
        (∀ i, Monotone (v i)) → (∀ i, IsSubmodular (v i)) → (∀ i, v i ∅ = 0) →
        ((alg n m).queries (Function.uncurry v)).length ≤ p.eval (n + m) ∧
        ∀ Y : Fin m → Fin n, bundleNashSocialWelfare v Y ≤
          (4 + ε) * bundleNashSocialWelfare v ((alg n m).run (Function.uncurry v))

end MathlibExt.GameTheory.FairDivision.Indivisible
