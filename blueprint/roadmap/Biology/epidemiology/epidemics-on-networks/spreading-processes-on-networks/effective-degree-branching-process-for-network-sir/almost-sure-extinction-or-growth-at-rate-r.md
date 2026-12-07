# Almost-sure extinction or growth at rate r

This page is about the long-run fate of the effective-degree branching process that approximates an SIR epidemic on a configuration-model network started by few infectives. It answers, in terms of one rate computed from the degree law, when the process dies out and how fast it grows when it survives.

**Model.** $N$ individuals form a configuration-model network with degree law $p_k = \mathbb{P}(D = k)$, $k \le k_{\max}$, where $D$ is the degree of a typical individual, with mean $\mu_D$ and size-biased law $\tilde p_k = k p_k/\mu_D$ (the degree $\tilde D$ of a neighbor). Infectives recover at rate $\gamma$ and transmit along each edge to a susceptible neighbor at rate $\tau$. Building the network as the epidemic progresses, an infective of type $k$ is one with $k$ unpaired stubs. For large $N$ the early epidemic is a continuous-time multitype branching process $\mathbf{Z}(t) = (Z_k(t))_{k \le k_{\max}}$: a type-$k$ individual recovers at rate $\gamma$, and at rate $\tau k$ it uses a stub, becoming type $k-1$ and creating a new infective of type $l$ with probability $\tilde p_{l+1}$ (its remaining stubs).

**Growth rate.** $r = \tau\mu_{\tilde D - 2} - \gamma$, where $\mu_{\tilde D - 2} = \mathbb{E}\tilde D - 2$; it is an eigenvalue of the mean generator $\boldsymbol\Omega$ of the process. The process dies out when no individual is left alive; it survives otherwise, and growing like $e^{rt}$ means that the total number alive, $\sum_k Z_k(t)$, grows at asymptotic exponential rate $r$.

**Theorem.** For the branching process $\mathbf{Z}(t)$, with $r$ the real-time (Malthusian) growth rate, the process dies out almost surely if $r \le 0$, and grows like $e^{rt}$ on survival if $r > 0$.

## Depends on

- [Generation sizes of the branching process](../../../stochastic-epidemic-models/branching-process-approximation-of-early-epidemi/bp-size.md)
- [Eigenvalues of the effective-degree matrix Omega](eigenvalues-of-the-effective-degree-matrix-omega.md)

## Proof depends on

- [Mean matrix of the effective-degree process](mean-matrix-of-the-effective-degree-process.md)
- [Eigenvalues of the effective-degree matrix Omega](eigenvalues-of-the-effective-degree-matrix-omega.md)

## Expansion

The condition $r > 0$ is equivalent to the classical network threshold $R_0 = \frac{\tau}{\tau + \gamma}(\mathbb{E}\tilde D - 1) > 1$, while $r$ itself measures real-time speed.

## Sources

- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75 (2017), 577–619, <https://doi.org/10.1007/s00285-016-1092-3>. Published version of arXiv:1601.07415, cited next; locators there refer to the arXiv version.
- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", arXiv (2016). Section 3, the paragraph after Eq. (3.4) (growth rate $r$). <https://doi.org/10.48550/arXiv.1601.07415>
