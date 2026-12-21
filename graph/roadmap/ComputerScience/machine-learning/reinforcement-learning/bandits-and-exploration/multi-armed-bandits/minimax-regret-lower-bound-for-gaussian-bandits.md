# Minimax regret lower bound for Gaussian bandits

Let $k \ge 2$ and $n \ge k - 1$ be integers. For every [policy](canonical-bandit-model/policy.md) $\pi$ there is a mean
vector $\mu \in [0, 1]^k$ such that, in the Gaussian bandit $\nu_\mu$ whose arm $i$ has law $\mathcal{N}(\mu_i, 1)$, the
[regret](canonical-bandit-model/regret.md) satisfies $R_n(\pi, \nu_\mu) \ge (1/27) \sqrt{(k - 1) n}$.

## Remarks

- *Theorem 15.2.* For $\mu \in \mathbb{R}^k$ the source writes $\nu_\mu$ for the Gaussian bandit whose arm $i$ pays
  rewards with law $\mathcal{N}(\mu_i, 1)$, and its Theorem 15.2 (Section 15.2, p. 199) says that when $k > 1$ and
  $n \ge k - 1$, every policy $\pi$ admits some mean vector $\mu \in [0, 1]^k$ with
  $R_n(\pi, \nu_\mu) \ge \frac{1}{27} \sqrt{(k - 1) n}$. The declaration takes $k \ge 2$,
  which for an integer $k$ is the source's $k > 1$.
- *The proof.* The source's proof combines the
  [divergence decomposition](divergence-decomposition-for-stochastic-bandits.md) on the canonical bandit model (its
  Lemma 15.1) with the
  [Bretagnolle–Huber inequality](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/bretagnolle-huber-inequality.md)
  (its Theorem 14.2) and the [regret decomposition](regret-decomposition-for-stochastic-bandits.md) (its Lemma 4.5).

## Related topics

- [Lai-Robbins asymptotic lower bound](lai-robbins-asymptotic-lower-bound.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Theorem 15.2 (p. 199) and its proof (Lemma 15.1, Lemma 4.5 and the Bretagnolle–Huber inequality, Theorem 14.2). <https://tor-lattimore.com/downloads/book/book.pdf>
