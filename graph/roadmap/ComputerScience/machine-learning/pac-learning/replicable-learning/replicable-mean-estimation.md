# Replicable bounded-mean and coin-bias estimation

Let $X$ be a measurable space, $\varphi : X \to [0, 1]$ a measurable function, and $\tau, \delta \in (0, 1]$, $\rho \in [0, 1]$ with $\rho > 2\delta$. The algorithm rSTAT sets $\alpha=2\tau/(\rho+1-2\delta)$ and draws a shared offset $s$ uniformly from $[0,\alpha]$. It cuts $[0,1]$ at the points $s+j\alpha$ strictly between $0$ and $1$, for integers $j\ge0$. The intervals include their left endpoints and the last interval also includes $1$. It returns the midpoint of the interval containing the empirical mean of $\varphi$. Including $1$ in the last interval makes the rule defined even when the empirical mean equals $1$. From a sample of size $\tilde O\big(1/(\tau^2(\rho - 2\delta)^2)\big)$ drawn i.i.d. from any distribution $D$ on $X$, it is $\rho$-replicable and returns a value within $\tau$ of $\mathbb{E}_{x \sim D}\varphi(x)$ except with probability $\delta$ (Impagliazzo, Lei, Pitassi and Sorrell, Algorithm 1 and Theorem 2.3). Since this holds for every $D$, rSTAT is strongly $\rho$-replicable and a $(\tau, \delta)$-estimator of the mean of $\varphi$; with $\varphi$ the indicator of $\text{true}$, it estimates the bias $\Pr_D[\text{true}]$ of a coin $D$ on $\{\text{true}, \text{false}\}$.

## Proof sketch

A Chernoff bound puts each empirical mean within $\tau' = \tau(\rho - 2\delta)/(\rho + 1 - 2\delta)$ of the mean except with probability $\delta$, and the midpoint moves the estimate by at most $\alpha/2$, for a total error at most $\tau$. Two runs with the same offset return different values only if a region endpoint falls between their empirical means, which happens with probability at most $2\tau'/\alpha = \rho - 2\delta$ when both means are accurate; adding the $2\delta$ failure probability gives $\rho$ (proof of Theorem 2.3).

## Depends on

- [Replicable algorithms with shared randomness](replicable-algorithms-with-shared-seed.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Proof depends on

- [Randomized-threshold and random-grid rounding lemmas](randomized-rounding-disagreement.md)

## Sources

- R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in Learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2022, Section 2, Algorithm 1 and Theorem 2.3; open copy: <https://arxiv.org/abs/2201.08430>.
- W. Hoeffding, "Probability Inequalities for Sums of Bounded Random Variables", Journal of the American Statistical Association, 1963.
