# Pareto optimal collateral equilibria are Walrasian

Consider a collateral equilibrium of an [economy with collateralized securities](economy-with-collateralized-securities.md), with prices $p, q$ and plans $(x^i, \varphi^i, \psi^i)$, in which every consumer's plan is financially interior. Suppose:

- the equilibrium allocation $(x^i)$ is Pareto optimal;
- some consumer $h$ consumes a positive amount of every good: $x^h_{s\ell} > 0$ for all $s, \ell$.

With the [marginal utilities](fundamental-collateral-and-liquidity-values.md) of consumer $h$, define prices $\pi_{s\ell} = MU^h_{s\ell}/\mu^h_0$.

**Theorem.** $\langle \pi, (x^i) \rangle$ is a [Walrasian equilibrium](walrasian-and-gei-equilibrium-with-durable-goods.md) of the durable goods economy $\langle (e^i, u_i) \rangle$.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)
- [Fundamental, collateral and liquidity values](fundamental-collateral-and-liquidity-values.md)
- [Walrasian and GEI equilibrium with durable goods](walrasian-and-gei-equilibrium-with-durable-goods.md)

## Proof depends on

- [Pricing of traded collateralized securities](pricing-of-traded-collateralized-securities.md)

## Proof sketch

A proof must write out:

- the reduction to traded securities;
- the argument that $q_j = FV^h_j$ for every traded security. The source shows that otherwise $h$ and a buyer could make a small Pareto-improving trade, financed from $h$'s positive consumption;
- the consequence $p_{0k} = FV^h_{0k} = \pi_{0k}$, and the proportionality of $p_s$ to $\pi_s$ for $s \ge 1$;
- the construction of bundles $a^j$ with $q_j = -p_0 \cdot a^j_0$ and $\operatorname{Del}((A^j, c^j), s, p) = p_s \cdot a^j_s$, and the conclusion that each $x^i$ is in the Walrasian budget set at $\pi$;
- the final step, that no consumer can do better in its Walrasian budget set. This uses Pareto optimality, quasi-concavity, monotonicity, $x^h \gg 0$ and the differentiability of $u_h$.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 4.6, Theorem 3 and its proof, pp. 464–465.
