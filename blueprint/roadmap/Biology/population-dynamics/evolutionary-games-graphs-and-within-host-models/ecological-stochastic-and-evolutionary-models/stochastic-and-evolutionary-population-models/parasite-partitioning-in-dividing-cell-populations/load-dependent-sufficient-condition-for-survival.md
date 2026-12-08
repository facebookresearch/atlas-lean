# Load-dependent sufficient condition for survival

This page concerns a parasite-infected dividing cell population in which the parasite growth, the noise, the death rate and the sharing of parasites at division may all depend on the parasite load of the cell. It asks when the mean number of living cells grows without bound.

**Model.** Cells divide at rate $r>0$. The parasite load $\mathfrak{X}_t$ of a cell follows, between divisions,

$$\mathfrak{X}_t=x+\int_0^t g(\mathfrak{X}_s)\,ds+\int_0^t\sqrt{2\sigma^2(\mathfrak{X}_s)}\,dB_s+\int_0^t\int_0^{p(\mathfrak{X}_{s-})}\int_{\mathbb{R}_+}z\,\widetilde Q(ds,du,dz)+\int_0^t\int_0^{\mathfrak{X}_{s-}}\int_{\mathbb{R}_+}z\,R(ds,du,dz),$$

where $g(x)$ is the drift, $\sigma^2(x)$ the variance function, $p(x)$ the rate of the compensated jumps, $B$ a standard Brownian motion, $\widetilde Q$ a compensated Poisson point measure with intensity $ds\,du\,\pi(dz)$ for a nonnegative measure $\pi$ on $\mathbb{R}_+$, and $R$ an independent Poisson point measure with intensity $ds\,du\,\rho(dz)$, $\rho(dz)\propto z^{-2-b}dz$ with $b\in(-1,0)$ (stable-type bursts, which can make the load explode in finite time). At division, a mother with load $x$ is replaced by two daughters with loads $\Theta(x)x$ and $(1-\Theta(x))x$, where $\Theta(x)\in(0,1)$ is symmetric. A cell with load $x$ dies at rate $q(x)$, and a cell is also dead once its load reaches $+\infty$. Let $\mathfrak{C}_t$ be the number of living cells (finite load) at time $t$, and write $\mathbb{E}_{\delta_x}$ for the expectation when the population starts from one cell with load $x$. A random variable $\Theta(x)$ is stochastically dominated by $\Theta$ when $\mathbb{P}(\Theta(x)>\theta)\le\mathbb{P}(\Theta>\theta)$ for every $\theta$, and $a\vee b$ denotes $\max(a,b)$.

**Key exponents.** For constants $g,\sigma\ge0$, $r>0$, $q\ge0$ and a symmetric random variable $\Theta\in(0,1)$ with law $\kappa$ and $\mathbb{E}|\ln\Theta|<\infty$, let

$$\Lambda(\lambda)=\lambda(g-\sigma^2)+\lambda^2\sigma^2+2r\big(\mathbb{E}[\Theta^\lambda]-1\big),\qquad \lambda^-=\inf\{\lambda<0:\Lambda(\lambda)<\infty\},$$

where $\mathbb{E}[\Theta^\lambda]=\int_0^1\theta^\lambda\,\kappa(d\theta)$, and set

$$\mathfrak{m}=\Lambda'(0+)=g-\sigma^2+2r\,\mathbb{E}[\ln\Theta],\qquad \hat\tau=\operatorname{argmin}_{(\lambda^-,0)}\Lambda,\qquad \kappa_{r,q}=\Lambda(\hat\tau)+r-q .$$

**Proposition.** The sufficient condition for $\mathbb{E}[\mathfrak{C}_t]\to\infty$ extends to load-dependent dynamics: drift $g(x)\le gx$, variance $\sigma^2(x)=\mathfrak{s}^2(x)x+\sigma^2x^2$ with $\mathfrak s$ $\tfrac12$-Hölder on compacts and $\mathfrak s(x)\sqrt x\le c\vee x^c$ for all $x\ge0$, for some finite constant $c>0$, compensated jumps at rate $p(x)=x$, $q(x)\le q<r$, and $\Theta(x)$ stochastically dominated by a $\Theta$ with $\mathbb{E}|\ln\Theta|<\infty$. That is, under these assumptions, with $\mathfrak{m}$ and $\kappa_{r,q}$ computed from the constants $g,\sigma,r,q$ and this $\Theta$, if $\mathfrak{m}\le0$ or ($\mathfrak{m}>0$ and $\kappa_{r,q}>0$), then $\mathbb{E}_{\delta_x}[\mathfrak{C}_t]\to\infty$ for every $x>0$. Since $\mathbb{E}[\ln\Theta]$ can be made arbitrarily negative, a sufficiently asymmetric kernel ensures $\mathfrak{m}\le0$ for any $(g,\sigma,r)$.

## Sources

- Aline Marguet and Charline Smadi, "Parasite infection in a cell population: role of the partitioning kernel", Journal of Mathematical Biology 89 (2024), 14, <https://doi.org/10.1007/s00285-024-02110-y>; numbering as in arXiv:2305.06962: Proposition 2.1 and the discussion after it.
