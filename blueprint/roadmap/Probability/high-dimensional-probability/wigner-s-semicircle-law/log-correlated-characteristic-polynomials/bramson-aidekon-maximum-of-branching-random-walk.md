# Bramson–Aïdékon convergence of the branching random walk extremum

For a non-lattice boundary-case branching random walk, the centered minimum $\min_{|u|=n} V(u) - \frac{3}{2}\log n$ converges in distribution with limiting survival tail $\mathbb{E}\bigl[\exp(-c_* D_\infty e^{x})\bigr]$ driven by the derivative martingale limit $D_\infty$, paralleling the Bramson / Lalley–Sellke theorem for branching Brownian motion.

Let $(V(u))_{|u| = n}$ be a one-dimensional branching random walk in the boundary case ($\psi(1) = 0$, $\psi'(1) = 0$, $\sigma^2 = \psi''(1) \in (0, \infty)$), and set $M_n^{\min} := \min_{|u| = n} V(u)$ (conventionally $+\infty$ on extinction). Assume that the step law is non-lattice and satisfies the finite moment conditions

$$
\mathbb{E}\!\left[X (\log_+ X)^2\right] < \infty, \qquad \mathbb{E}\!\left[\widetilde{X} \log_+ \widetilde{X}\right] < \infty,
$$

where $X := \sum_{|u|=1} e^{-V(u)}$ and $\widetilde{X} := \sum_{|u|=1} V(u)_+ e^{-V(u)}$. Let $D_\infty = \lim_{n \to \infty} D_n$ be the almost-sure limit of the critical derivative martingale ($D_\infty > 0$ almost surely on the survival set). Then there exists a strictly positive constant $c_* > 0$ such that for every $x \in \mathbb{R}$,

$$
\lim_{n \to \infty} \mathbb{P}\!\left(M_n^{\min} - \frac{3}{2} \log n > x\right) = \mathbb{E}\Bigl[\exp\bigl(-c_* D_\infty e^{x}\bigr)\Bigr].
$$

In the continuous-time counterpart of standard binary branching Brownian motion ($\max_{u \in \mathcal{N}_t} X_u(t)$ with branching rate $1$ and unit diffusion variance), Bramson (1978, 1983) proved convergence with the logarithmic shift $-\frac{3}{2\sqrt{2}} \log t$, and Lalley–Sellke (1987) identified the limiting distribution in terms of the almost-sure limit $Z_\infty := \lim_{t \to \infty} \sum_{u \in \mathcal{N}_t} (\sqrt{2}\, t - X_u(t)) e^{\sqrt{2} X_u(t) - 2t} > 0$ of the BBM derivative martingale and a deterministic constant $C_{\mathrm{BBM}} > 0$:

$$
\lim_{t \to \infty} \mathbb{P}\!\left(\max_{u \in \mathcal{N}_t} X_u(t) - \sqrt{2}\, t + \frac{3}{2\sqrt{2}} \log t \le x\right) = \mathbb{E}\Bigl[\exp\bigl(-C_{\mathrm{BBM}} Z_\infty e^{-\sqrt{2}\, x}\bigr)\Bigr], \qquad x \in \mathbb{R},
$$

providing the tree-indexed prototype for the $-\frac{3}{4}\log\log N$ shift and randomly shifted Gumbel law of 1D log-correlated random matrix fields.

## Depends on

- [Branching random walk and the critical derivative martingale](branching-random-walk-and-derivative-martingale.md)

## Proof depends on

- [Branching random walk and the critical derivative martingale](branching-random-walk-and-derivative-martingale.md)
- [The Kesten–Stigum theorem](../../../branching-processes/galton-watson-process/kesten-stigum-theorem.md)

## Sources

- E. Aïdékon, *Convergence in law of the minimum of a branching random walk*, Ann. Probab. 41 (2013), no. 3A, 1362–1426, [DOI](https://doi.org/10.1214/12-AOP750), Section 1, Theorem 1.1.
- M. D. Bramson, *Maximal displacement of branching Brownian motion*, Comm. Pure Appl. Math. 31 (1978), no. 5, 531–581, [DOI](https://doi.org/10.1002/cpa.3160310502), Theorem 1.
- M. D. Bramson, *Convergence of solutions of the Kolmogorov equation to travelling waves*, Mem. Amer. Math. Soc. 44 (1983), no. 285, [AMS](https://doi.org/10.1090/memo/0285), Theorem A.
- S. P. Lalley and T. Sellke, *A conditional limit theorem for the frontier of a branching Brownian motion*, Ann. Probab. 15 (1987), no. 3, 1052–1061, [DOI](https://doi.org/10.1214/aop/1176992080), Theorem 1 (derivative-martingale representation $Z_\infty$).
