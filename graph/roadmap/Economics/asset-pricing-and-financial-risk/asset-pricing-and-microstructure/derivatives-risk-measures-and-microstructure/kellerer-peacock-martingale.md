# Kellerer theorem on martingales with given marginals

A time-indexed family of integrable laws on the line is the family of marginals of some Markov martingale exactly when it increases in convex order; for call prices this is the absence of calendar spread arbitrage.

**Setting.** Let $\mathcal{T}\subset[0,\infty)$ be an index set and $(\mu_t)_{t\in\mathcal{T}}$ probability measures on $\mathbb{R}$ with $\int|x|\,\mu_t(\mathrm{d}x)<\infty$. Write $\mu\le_{c}\nu$ if $\int\phi\,\mathrm{d}\mu\le\int\phi\,\mathrm{d}\nu$ for every convex $\phi:\mathbb{R}\to\mathbb{R}$; equivalently the means agree and

$$
\int(x-K)^+\,\mu(\mathrm{d}x)\le\int(x-K)^+\,\nu(\mathrm{d}x)\qquad\text{for all }K\in\mathbb{R}.
$$

**Theorem (Kellerer 1972).** There is a martingale $(M_t)_{t\in\mathcal{T}}$ with $M_t\sim\mu_t$ for all $t\in\mathcal{T}$ if and only if $\mu_s\le_c\mu_t$ whenever $s\le t$. In that case $M$ can be chosen to be a Markov process.

**Financial reading.** With zero interest rates and call prices $c(t,K)=\int(x-K)^+\mu_t(\mathrm{d}x)$, the prices are consistent with a martingale price process if and only if $c(t,K)$ is nondecreasing in $t$ for each $K$ and the forward $\int x\,\mu_t(\mathrm{d}x)$ is constant.

## Expansion

- Necessity: Jensen's conditional inequality shows that martingale marginals increase in convex order.
- For two marginals, Strassen's theorem provides a martingale transition kernel from $\mu_s$ to $\mu_t$.
- Compose kernels along finite chains of times to get Markov martingales with finitely many prescribed marginals.
- Pass to arbitrary index sets by choosing Lipschitz kernels and a compactness argument for Markov compositions.

## Depends on

None.

## Proof depends on

None.

## Sources

- [H. G. Kellerer, Markov-Komposition und eine Anwendung auf Martingale, Mathematische Annalen 198 (1972), 99-122](https://doi.org/10.1007/bf01432281)
- V. Strassen, The existence of probability measures with given marginals, Annals of Mathematical Statistics 36 (1965), 423-439 (two-marginal case).
