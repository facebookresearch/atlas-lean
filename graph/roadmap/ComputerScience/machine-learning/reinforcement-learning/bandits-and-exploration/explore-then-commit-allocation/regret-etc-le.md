# Regret of explore-then-commit

Let $\nu = (P_1, \dots, P_k)$ be a stochastic $k$-armed
bandit (`StochasticBandit`), $k \ge 1$, whose reward laws are $1$-subgaussian: for every arm $i$,
the centred reward $x \mapsto x - \mu_i$, where $\mu_i$ is the mean (`StochasticBandit.mean`) of
arm $i$, has a sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with parameter $1$
under $P_i$. Let $\mu^* = \max_i \mu_i$ be the largest mean (`StochasticBandit.maxMean`) and
$\Delta_i = \mu^* - \mu_i$ the suboptimality gap of arm $i$. For all integers $m \ge 0$ and
$n \ge mk$, the regret (`regret`) $R_n$ over $n$ rounds of explore-then-commit with parameter $m$
(`etc`) on $\nu$ satisfies

$$R_n \le m \sum_{i=1}^{k} \Delta_i + (n - mk) \sum_{i=1}^{k} \Delta_i e^{-m \Delta_i^2 / 4}.$$

The source states it for $1 \le m \le n / k$; it is proved here for $m = 0$ as well, and so for
the horizon $n = 0$. Explore-then-commit commits here to the least arm of largest mean in its
exploration rounds (`etcArm`), where the source breaks ties arbitrarily. In Lean, the arms are
`Fin k`, the source's arm $i$ being `i - 1`, and $e^x$ is `Real.exp x`.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401; authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Theorem 6.1, p. 92 (states it for $1 \le m \le n / k$, for explore-then-commit as in Algorithm 1, p. 92).
