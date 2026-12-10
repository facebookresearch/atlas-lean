# A nearby equivalent measure under which a wealth process is a local martingale numéraire

In a [semimartingale market with nonnegative wealth processes](semimartingale-market-and-arbitrage-of-the-first-kind.md), assume condition $\mathrm{NA}_1$. Then for every $\epsilon > 0$ there is a probability measure $\tilde P$ such that

1. $\tilde P$ is equivalent to $P$ on $\mathcal F(T)$;
2. $\sup_{A \in \mathcal F} |\tilde P[A] - P[A]| \le \epsilon$;
3. some strictly positive wealth process $\tilde X \in \mathcal X$ with $\tilde X(0) = 1$, whose left limits are also strictly positive, makes $X / \tilde X$ a local $\tilde P$-martingale for every $X \in \mathcal X$.

## Depends on

- [Semimartingale market and arbitrage of the first kind](semimartingale-market-and-arbitrage-of-the-first-kind.md)

## Proof route

After an equivalent change of measure at total-variation cost $\epsilon/2$ that makes $S$ a special semimartingale, the predictable characteristics $(a, c, \kappa)$ of $S$ with respect to a dominating process are used. Condition $\mathrm{NA}_1$ restricts these characteristics, a further change of measure built from them adjusts the jump compensator, and the log-optimal wealth process for the modified measure is taken as $\tilde X$; its reciprocal turns all nonnegative wealth processes into local martingales.

## Sources

- C. Kardaras, "Market viability via absence of arbitrage of the first kind", *Finance and Stochastics* 16(4):651–667, 2012, <https://doi.org/10.1007/s00780-012-0172-5>, read from the published version linked on the author's publication page <http://stats.lse.ac.uk/kardaras/>: Section 3.1, Theorem 3.1; Section 3.2, its proof.
