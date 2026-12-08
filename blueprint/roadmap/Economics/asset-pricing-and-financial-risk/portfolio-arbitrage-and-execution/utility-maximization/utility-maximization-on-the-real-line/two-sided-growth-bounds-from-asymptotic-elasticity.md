# Two-sided growth bounds from asymptotic elasticity at infinity

Let $U : \mathbb R \to \mathbb R$ be concave and nondecreasing with $U(0) = 0$, and let $\tilde x > 0$ and $0 < \gamma < 1$ satisfy $U(\lambda x) \le \lambda^\gamma U(x)$ for $x \ge \tilde x$ and $\lambda \ge 1$, as in the [discrete-time utility maximization problem](discrete-time-utility-maximization-problem.md). Then with $C = \max(U(\tilde x), 1)$, for all $x \in \mathbb R$ and $\lambda \ge 1$,

$$U(\lambda x) \le \lambda U(x) + C \lambda^\gamma \quad \text{and} \quad U(\lambda x) \le \lambda^\gamma U(x) + C \lambda^\gamma .$$

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof

Since $U$ is nondecreasing with $U(0) = 0$, $U \ge 0$ on $[0, \infty[$ and $U \le 0$ on $]-\infty, 0]$; also $\lambda^\gamma \le \lambda$.

- $x \ge \tilde x$: $U(\lambda x) \le \lambda^\gamma U(x) \le \lambda U(x)$, since $U(x) \ge 0$; both bounds follow.
- $0 \le x < \tilde x$:

    $$U(\lambda x) \le U(\lambda \tilde x) \le \lambda^\gamma U(\tilde x) \le C \lambda^\gamma,$$

    and $\lambda U(x), \lambda^\gamma U(x) \ge 0$.

- $x < 0$: concavity with $U(0) = 0$ gives

    $$U(x) = U(\lambda^{-1} (\lambda x) + (1 - \lambda^{-1}) \cdot 0) \ge \lambda^{-1} U(\lambda x),$$

    so $U(\lambda x) \le \lambda U(x)$, which is the first bound. As $U(x) \le 0$ and $\lambda \ge \lambda^\gamma$, $\lambda U(x) \le \lambda^\gamma U(x)$, which gives the second.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 5, Proposition 5.1 and its proof.
