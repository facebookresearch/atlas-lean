# Parameter thresholds for infected cell survival

This page concerns a parasite-infected dividing cell population. It asks how the large-time limit of the mean number of living cells depends on each model parameter (the parasite growth rate, the diffusion coefficient, and the cell division and death rates) when the other parameters are held fixed.

**Model.** Cells divide at rate $r>0$ and die at rate $q\ge0$. The parasite load $\mathfrak{X}_t$ of a cell follows, between divisions,

$$\mathfrak{X}_t=x+g\int_0^t\mathfrak{X}_s\,ds+\int_0^t\sqrt{2\sigma^2\mathfrak{X}_s^2}\,dB_s+\int_0^t\int_0^{\mathfrak{X}_{s-}}\int_{\mathbb{R}_+}z\,R(ds,du,dz),$$

with $g,\sigma\ge0$, $B$ a standard Brownian motion and $R$ a Poisson point measure with intensity $ds\,du\,\rho(dz)$, $\rho(dz)\propto z^{-2-b}dz$ with $b\in(-1,0)$ (stable-type bursts, which can make the load explode in finite time). At division, a mother with load $x$ is replaced by two daughters with loads $\Theta x$ and $(1-\Theta)x$, where $\Theta\in(0,1)$ is symmetric with law $\kappa$ and $\mathbb{E}|\ln\Theta|<\infty$. A cell is dead once its load reaches $+\infty$. Let $\mathfrak{C}_t$ be the number of living cells (finite load) at time $t$, and write $\mathbb{E}_{\delta_x}$ for the expectation when the population starts from one cell with load $x$.

**The limit.** For an initial load $x>0$, write $\mathfrak{A}_x(g,\sigma,r,q)=\lim_{t\to\infty}\mathbb{E}_{\delta_x}[\mathfrak{C}_t]$ for the large-time limit of the mean number of living cells, seen as a function of the parameters $(g,\sigma,r,q)$. Below, "the limit" means $\mathfrak{A}_x$ as one parameter varies and all the others are fixed.

**Lemma.** Suppose $q\ne r$ and let $x>0$. Each of $q,r,g,\sigma$ has a threshold value at which the limit switches between $0$ and $\infty$, with fewer survivors for larger $g$ or $q$ and more for larger $r$ or $\sigma$.

## Sources

- Aline Marguet and Charline Smadi, "Parasite infection in a cell population: role of the partitioning kernel", Journal of Mathematical Biology 89 (2024), 14, <https://doi.org/10.1007/s00285-024-02110-y>; numbering as in arXiv:2305.06962: Lemma 2.5.
