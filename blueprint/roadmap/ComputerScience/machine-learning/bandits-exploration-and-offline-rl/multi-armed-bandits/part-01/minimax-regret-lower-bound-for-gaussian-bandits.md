# Minimax regret lower bound for Gaussian bandits

Let $k \ge 2$ and $n \ge k - 1$ be integers. For every [policy](../canonical-bandit-model/policy.md) $\pi$ there is a mean
vector $\mu \in [0, 1]^k$ such that, in the Gaussian bandit $\nu_\mu$ whose arm $i$ has law $\mathcal{N}(\mu_i, 1)$, the
[regret](../canonical-bandit-model/regret.md) satisfies $R_n(\pi, \nu_\mu) \ge (1/27) \sqrt{(k - 1) n}$.

## Remarks

- *Theorem 15.2.* The source defines: "Given $\mu \in \mathbb{R}^k$, let $\nu_\mu$ be the Gaussian bandit for which the
  $i$th arm has reward distribution $\mathcal{N}(\mu_i, 1)$." and states: "Theorem 15.2. Let $k > 1$ and $n \ge k - 1$.
  Then, for any policy $\pi$, there exists a mean vector $\mu \in [0, 1]^k$ such that
  $R_n(\pi, \nu_\mu) \ge \frac{1}{27} \sqrt{(k - 1) n}$." (Section 15.2, p. 199). The declaration takes $k \ge 2$,
  which for an integer $k$ is the source's $k > 1$.
- *The proof.* The source's proof combines the
  [divergence decomposition](divergence-decomposition-for-stochastic-bandits.md) on the canonical bandit model (its
  Lemma 15.1) with the
  [Bretagnolle–Huber inequality](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/bretagnolle-huber-inequality.md)
  (its Theorem 14.2) and the [regret decomposition](../part-02/regret-decomposition-for-stochastic-bandits.md) (its Lemma 4.5).

## Related topics

- [Lai-Robbins asymptotic lower bound](lai-robbins-asymptotic-lower-bound.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Theorem 15.2 (p. 199) and its proof (Lemma 15.1, Lemma 4.5 and the Bretagnolle–Huber inequality, Theorem 14.2). <https://tor-lattimore.com/downloads/book/book.pdf>
