# Achievability of the information limit on grids

Fix an error rate $\theta$ with $0 < \theta < \tfrac12$, an exponent $\beta$ with $\tfrac16 \le \beta < \tfrac12$ and $\varepsilon > 0$. For each natural number $k$ let $G_k$ be the [graph](grid-graph.md) on the $n = k^2$ integer points of a $k \times k$ square in which two distinct points are adjacent when their Euclidean distance is at most $n^\beta$. Every point carries an unknown label in $\{0, 1\}$. On each edge an independent Poisson number of samples with mean $\lambda_k \ge 0$ is taken, and each sample is the parity (sum modulo 2) of the two labels, flipped independently with probability $\theta$. Let $m_k = \lambda_k\,|E(G_k)|$ be the expected total number of samples, and let

$$m^*_k = \frac{\max\{\tfrac12, 4\beta\}\, n \log n}{1 - e^{-\mathrm{KL}(1/2 \,\|\, \theta)}},$$

where $\mathrm{KL}(1/2 \,\|\, \theta)$ is the Kullback–Leibler divergence, with the natural logarithm, of the Bernoulli law with parameter $\tfrac12$ from the one with parameter $\theta$.

If $m_k \ge (1 + \varepsilon)\, m^*_k$ for all sufficiently large $k$, then there are estimators $\psi_k$, functions of the samples, such that the largest probability, over all labellings, that $\psi_k$ returns neither the labelling nor its global flip tends to $0$ as $k \to \infty$.

The source states this for $0 < \beta < \tfrac12$.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 2 (2), equation (11), achievability part.
