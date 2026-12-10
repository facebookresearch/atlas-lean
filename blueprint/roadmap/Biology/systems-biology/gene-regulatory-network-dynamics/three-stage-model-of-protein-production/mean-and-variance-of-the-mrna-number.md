# Mean and variance of the mRNA number

This page is about a gene that switches on and off at random and makes mRNAs whose lifetimes have an arbitrary distribution. It answers this question: at equilibrium, what are the mean and the variance of the number of mRNAs present?

**Model.** A gene switches between active and inactive states as a two-state Markov process $Y(t) \in \{0, 1\}$, with activation rate $\lambda_1^+$ and inactivation rate $\lambda_1^-$. Write $\Lambda = \lambda_1^+ + \lambda_1^-$ and $\delta_+ = \lambda_1^+/\Lambda$ for the stationary probability of being active. While the gene is active, mRNAs are created at the instants of a Poisson process of rate $\lambda_2$. Each mRNA lives an independent time with **arbitrary** distribution $F_2$ on $\mathbb{R}_+ = [0, \infty)$. Its mean is $\mathbb{E}\sigma_2$, where $\sigma_2$ is a random lifetime with distribution $F_2$ and $\mathbb{E}$ denotes expectation. Set $\rho_2 = \lambda_2 \mathbb{E}\sigma_2$. Let $\overline F_2(x) = (1 - F_2([0,x]))/\mathbb{E}\sigma_2$ be the normalized tail, the density of the equilibrium residual lifetime. Here $F_2([0,x])$ is the probability that an mRNA lifetime is at most $x$.

**Representation.** At equilibrium, let $\mathcal{N}_{\lambda_2}$ be a marked Poisson process of intensity $\lambda_2\,\mathrm{d}u \otimes F_2(\mathrm{d}v)$, with creation time $u$ and lifetime $v$, independent of the stationary process $Y$. Then the number of mRNAs present at time $0$ is

$$
M = \int_{\mathbb{R}\times\mathbb{R}_+} \mathbf{1}\{u \le 0 \le u + v,\ Y(u) = 1\}\,\mathcal{N}_{\lambda_2}(\mathrm{d}u, \mathrm{d}v),
$$

where $\mathbf{1}\{\cdot\}$ is the indicator, equal to $1$ when the condition holds and $0$ otherwise.

**Notation for the formula.** $\operatorname{Var}$ denotes variance and $e^{-\Lambda v}$ is the exponential function. The symbol $\int_0^\infty$ denotes integration over $[0, \infty)$. In the double integral below, $u$ and $v$ are integration variables that each range over $[0, \infty)$. The inner integral is in $u$ and the outer integral is in $v$.

**Theorem.** At equilibrium,

$$
\mathbb{E}(M) = \delta_+\rho_2, \qquad \operatorname{Var}(M) = \mathbb{E}(M) + 2\rho_2^2\,\delta_+(1 - \delta_+)\int_0^\infty\!\!\int_0^\infty e^{-\Lambda v}\,\overline F_2(u)\,\overline F_2(u + v)\,\mathrm{d}u\,\mathrm{d}v .
$$

## Expansion

The marked Poisson process $\mathcal{M} = \int \mathbf{1}\{Y(u) = 1\}\,\delta_{(u,v)}\,\mathcal{N}_{\lambda_2}(\mathrm{d}u, \mathrm{d}v)$ of mRNA creation times and lifetimes is a Poisson process thinned by the independent gene state. Here $\delta_{(u,v)}$ is the Dirac mass at $(u,v)$. Conditionally on $Y$, $M$ is Poisson with mean $\lambda_2\int \mathbf{1}\{Y(u) = 1\}(1 - F_2(-u))\,\mathrm{d}u$, so the law of total variance gives the Poisson term $\mathbb{E}(M)$ plus the variance of this conditional mean. That variance is computed from the stationary covariance of the telegraph process, $\operatorname{Cov}(Y(u), Y(w)) = \delta_+(1 - \delta_+)e^{-\Lambda|u - w|}$.

## Sources

- Vincent Fromion, Emanuele Leoncini and Philippe Robert, "Stochastic Gene Expression in Cells: A Point Process Approach", arXiv (2012), Proposition 2 (Section 3), <https://doi.org/10.48550/arXiv.1206.0362>.
