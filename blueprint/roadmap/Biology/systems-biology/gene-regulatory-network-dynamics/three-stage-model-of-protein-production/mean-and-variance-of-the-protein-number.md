# Mean and variance of the protein number

This page is about the three-stage model of protein production. A randomly switching gene makes mRNAs, and the mRNAs make proteins. The lifetimes of mRNAs and of proteins have arbitrary distributions. It answers this question: at equilibrium, what are the mean and the variance of the number of proteins?

**Model.** A gene switches between active and inactive states as a two-state Markov process $Y(t) \in \{0, 1\}$, with activation rate $\lambda_1^+$ and inactivation rate $\lambda_1^-$. Write $\Lambda = \lambda_1^+ + \lambda_1^-$ and $\delta_+ = \lambda_1^+/\Lambda$ for the stationary probability of being active. While the gene is active, mRNAs are created at the instants of a Poisson process of rate $\lambda_2$. Each mRNA lives an independent time with **arbitrary** distribution $F_2$ (mean $\mathbb{E}\sigma_2$). While alive, it produces proteins at the instants of a Poisson process of rate $\lambda_3$. Each protein lives an independent time with arbitrary distribution $F_3$ (mean $\mathbb{E}\sigma_3$). Here, for $j = 2, 3$, $\sigma_j$ is a random lifetime with distribution $F_j$ on $\mathbb{R}_+ = [0, \infty)$, and $\mathbb{E}$ denotes expectation. Set $\rho_2 = \lambda_2 \mathbb{E}\sigma_2$ and $\rho_3 = \lambda_3\mathbb{E}\sigma_3$. Let $\overline F_j(x) = (1 - F_j([0,x]))/\mathbb{E}\sigma_j$ be the normalized tail, the density of the equilibrium residual lifetime. Here $F_j([0,x])$ is the probability that a lifetime with distribution $F_j$ is at most $x$, and $F_2(\mathrm{d}t)$ denotes integration against the distribution $F_2$.

**Representation.** At equilibrium, mRNA creations are described by a marked Poisson process $\mathcal{N}_{\lambda_2}$ of intensity $\lambda_2\,\mathrm{d}u \otimes F_2(\mathrm{d}v)$, with creation time $u$ and lifetime $v$, independent of the stationary process $Y$. Only the points with $Y(u) = 1$ are kept. The number $P$ of proteins present at time $0$ has a two-level representation, with an independent marked Poisson process of protein creations attached to each mRNA during its lifetime.

**Notation for the formula.** $\operatorname{Var}$ denotes variance, $e$ is the exponential function and $|\cdot|$ is the absolute value. The symbol $\int_0^\infty$ denotes integration over $[0, \infty)$ in the variable $s$. The integral $\int_{\mathbb{R}_+}\cdots F_2(\mathrm{d}t)$ is in the variable $t$ against the distribution $F_2$. The symbol $\int_{-s}^{(t - s)\wedge 0}$ denotes integration in the variable $u$ from $-s$ to $(t - s)\wedge 0$, where $a \wedge b$ is the minimum of $a$ and $b$. The integral over $\mathbb{R}_+^4$ is in four integration variables $u_1, u_2, v_1, v_2$, each ranging over $[0, \infty)$. The symbol $\prod_{i=1}^2$ is the product of the factors for $i = 1$ and $i = 2$.

**Theorem.** At equilibrium, $\mathbb{E}(P) = \delta_+\rho_2\rho_3$ and

$$
\begin{aligned}
\operatorname{Var}(P) = \mathbb{E}(P) &+ \lambda_2\rho_3^2\,\delta_+\int_0^\infty\!\!\int_{\mathbb{R}_+}\Big[\int_{-s}^{(t - s)\wedge 0}\overline F_3(-u)\,\mathrm{d}u\Big]^2\,\mathrm{d}s\,F_2(\mathrm{d}t)\\
&+ \rho_2^2\rho_3^2\,\delta_+(1 - \delta_+)\int_{\mathbb{R}_+^4} e^{-\Lambda|(u_1 - u_2) + (v_1 - v_2)|}\prod_{i=1}^2 \overline F_2(u_i)\,\overline F_3(v_i)\,\mathrm{d}u_i\,\mathrm{d}v_i .
\end{aligned}
$$

The source's (9) prints $\overline F_3(u)$ in the inner integral of the first excess term, which makes that term infinite. $\overline F_3(-u)$ follows from the conditional mean displayed before its Theorem 2. The first excess term is the noise from random mRNA lifetimes and translation bursts. The second is the noise from gene switching, which vanishes when $\delta_+ \in \{0, 1\}$.

## Expansion

Conditionally on the gene state, counts built on a marked Poisson process are Poisson, so the law of total variance applies. For proteins this conditioning is applied twice, first on $Y$ and then on the mRNA process, with Laplace functionals of marked Poisson processes. The gene-switching term comes from the stationary covariance of the telegraph process, $\operatorname{Cov}(Y(u), Y(w)) = \delta_+(1 - \delta_+)e^{-\Lambda|u - w|}$. With exponential lifetimes the formulas recover the classical Markovian results obtained from Fokker-Planck equations. Comparing exponential with deterministic or Gaussian lifetimes of the same mean shows that the shape of the lifetime distribution, not only its mean, changes the protein variance.

## Sources

- Vincent Fromion, Emanuele Leoncini and Philippe Robert, "Stochastic Gene Expression in Cells: A Point Process Approach", arXiv (2012), Theorem 2 (Section 4), <https://doi.org/10.48550/arXiv.1206.0362>.
