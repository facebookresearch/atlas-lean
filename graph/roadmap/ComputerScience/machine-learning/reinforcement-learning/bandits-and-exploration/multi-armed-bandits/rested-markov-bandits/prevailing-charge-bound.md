# Prevailing-charge bound for one arm of a rested Markov bandit

Let a [rested Markov bandit](rested-markov-bandit.md) have arms $(S_j, P_j, r_j)$ for $j = 1, \dots, k$, let
$0 < \alpha < 1$, for each arm $j$ let $g_j$ be the
[Gittins index](../../../../../heuristic-search-and-planning/markov-decision-processes/gittins-index.md) of the Markov
arm $(S_j, P_j, r_j)$ for the discount $\alpha$, and fix a policy $\pi$ for the bandit, a joint state $x$ and an arm
$i$. Along a history $(x_0, a_0, x_1, a_1, \dots)$, the prevailing charge of arm $i$ at round $t$ is

$$
G_i(t) = \min_{0 \le s \le t} g_i\bigl(x_s(i)\bigr).
$$

Then

$$
\sum_{t=0}^{\infty} \alpha^t \, \mathbb{E}^\pi_x\Bigl[r_i\bigl(x_t(i)\bigr) \mathbf{1}\{a_t = i\}\Bigr] \le \sum_{t=0}^{\infty} \alpha^t \, \mathbb{E}^\pi_x\Bigl[G_i(t) \mathbf{1}\{a_t = i\}\Bigr],
$$

where, in the terms of round $t$, $\mathbb{E}^\pi_x$ is the expectation under the
[law of the histories](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
of length $t + 1$ of $\pi$ from $x_0 = x$. If $\pi$ is a [Gittins index policy](gittins-index-policy.md) from $x$ for
the discount $\alpha$, the inequality is an equality.

## Depends on

- [Rested Markov bandit](rested-markov-bandit.md)
- [Gittins index of a finite Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/gittins-index.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Gittins index policy](gittins-index-policy.md)

## Proof depends on

- [Retirement value of a Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/retirement-value.md)
- [The retirement value is nonnegative](../../../../../heuristic-search-and-planning/markov-decision-processes/retirement-value-nonneg.md)
- [The retirement value vanishes exactly for charges at least the index](../../../../../heuristic-search-and-planning/markov-decision-processes/retirement-value-eq-zero-iff.md)
- [Lemma 35.7(b)](../../../../../heuristic-search-and-planning/markov-decision-processes/retirement-value-eq-of-le-gittins-index.md)
- [Lemma 35.7(c)](../../../../../heuristic-search-and-planning/markov-decision-processes/ratio-first-exit-eq-gittins-index.md)
- [First exit from a set of states](../../../../../heuristic-search-and-planning/markov-decision-processes/first-exit.md)
- [Stopped discounted sum of a Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/stopped-sum.md)
- [Law of the first transitions of a Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/law.md)
- [Mass of a finite history](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/law-to-real-apply.md)
- [Mass of a history extended by one round](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/law-to-real-apply-succ.md)
- [Marginal consistency of the history laws](../../../../../heuristic-search-and-planning/markov-decision-processes/map-fst-law-succ.md)
- [Integrating over the last round of a history](../../../../../heuristic-search-and-planning/markov-decision-processes/sum-law-succ-mul.md)
- [Bound on stopped discounted sums](../../../../../heuristic-search-and-planning/markov-decision-processes/abs-stopped-sum-le.md)
- [Termwise comparison of finite sums](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Comparison test for summable families](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/comparison-test-for-summable-families.md)
- [Partial sums of a summable sequence converge to its sum](../../../../../../Topology/infinite-sums/partial-sums-of-a-summable-sequence-converge-to-its-sum.md)
- [Limit of a finite sum](../../../../../../Topology/topological-groups/limit-of-a-finite-sum.md)
- [Limit of a constant multiple](../../../../../../Topology/topological-groups/limit-of-a-constant-multiple.md)
- [Powers of a nonnegative number below one tend to zero](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/powers-of-a-nonnegative-number-below-one-tend-to-zero.md)
- [Limits preserve non-strict inequalities](../../../../../../Topology/ordered-topological-spaces/limits-preserve-non-strict-inequalities.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §35.4.2: the
  prevailing charge, p. 451, and Theorem 35.9, Part 1 of its proof, p. 452. The source states the inequality and the
  equality for the expectations of the two series, with rounds numbered from $1$; the page takes the series of
  expectations, with rounds numbered from $0$. <https://tor-lattimore.com/downloads/book/book.pdf>
