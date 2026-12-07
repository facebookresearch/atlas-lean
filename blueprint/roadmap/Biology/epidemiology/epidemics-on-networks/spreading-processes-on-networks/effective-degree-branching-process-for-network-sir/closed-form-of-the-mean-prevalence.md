# Closed form of the mean prevalence

This page is about the expected number of infectives over time in the effective-degree branching process that approximates the early SIR epidemic on a configuration-model network. It answers what this mean is in closed form, given the degree of the initial infective, and how it behaves for large times.

**Model.** $N$ individuals form a configuration-model network with degree law $p_k = \mathbb{P}(D = k)$, $k \le k_{\max}$, where $D$ is the degree of a typical individual, with mean $\mu_D$ and size-biased law $\tilde p_k = k p_k/\mu_D$ (the degree $\tilde D$ of a neighbor). Infectives recover at rate $\gamma$ and transmit along each edge to a susceptible neighbor at rate $\tau$. Building the network as the epidemic progresses, an infective of type $k$ is one with $k$ unpaired stubs. For large $N$ the early epidemic is a continuous-time multitype branching process $\mathbf{Z}(t) = (Z_k(t))_{k \le k_{\max}}$: a type-$k$ individual recovers at rate $\gamma$, and at rate $\tau k$ it uses a stub, becoming type $k-1$ and creating a new infective of type $l$ with probability $\tilde p_{l+1}$ (its remaining stubs). Types range over $\{0, 1, \dots, k_{\max}\}$, and $\tilde p_{k_{\max}+1} = 0$.

**Mean behavior.** The mean matrix is $\mathbf{M}(t) = [\mathbb{E}Z^{(i)}_j(t)] = e^{\boldsymbol\Omega t}$, where $Z^{(i)}_j(t)$ is the number of type-$j$ individuals at time $t$ starting from one individual of type $i$, and $\Omega_{l,k} = \tau l(\tilde p_{k+1} + \delta_{l,k+1}) - (\gamma + \tau l)\delta_{l,k}$ with $\delta_{l,k}$ the Kronecker delta. The eigenvalues of $\boldsymbol\Omega$ are $-\gamma - i\tau$ for $i \in \{0, 2, \dots, k_{\max}\}$ and $r = \tau\mu_{\tilde D - 2} - \gamma$, where $\mu_{\tilde D - 2} = \mathbb{E}\tilde D - 2$. The dominant eigenvalue is the eigenvalue with the largest real part. $\mathbf{n} = (k)_k$ is the vector of types and $\mathbf{1}$ the vector of ones. $\mathbf{m}(t) = \mathbb{E}\,\mathbf{Z}(t)$, where $\mathbf{m}(t)_k$ is the expected total number of infectives at time $t$ starting from one infective of type $k$; that is, $\mathbf{m}(t) = \mathbf{M}(t)\mathbf{1}$. Limits of vectors are taken entrywise.

**Theorem.** (1) If $\mathbb{E}\tilde D > 2$ (equivalently $r > -\gamma$), $r$ is the dominant eigenvalue and $\mathbf{m}(t) = \mu_{\tilde D - 2}^{-1}\big(e^{rt} - e^{-\gamma t}\big)\mathbf{n} + e^{-\gamma t}\mathbf{1}$ for all $t \ge 0$, $\lim_{t\to\infty} e^{-rt}\mathbf{m}(t) = \mu_{\tilde D - 2}^{-1}\mathbf{n}$, with $e^{-rt}\mathbf{m}(t) - \mu_{\tilde D - 2}^{-1}\mathbf{n} = e^{-(r+\gamma)t}\big(\mathbf{1} - \mu_{\tilde D - 2}^{-1}\mathbf{n}\big)$. (2) If $\mathbb{E}\tilde D < 2$ (equivalently $r < -\gamma$), the dominant eigenvalue is $-\gamma$; the formula for $\mathbf{m}(t)$ above still holds, and $\lim_{t\to\infty} e^{\gamma t}\mathbf{m}(t) = \mathbf{1} - \mu_{\tilde D - 2}^{-1}\mathbf{n}$, while $e^{-rt}\mathbf{m}(t)_k \to \infty$ for $k \ge 1$. (3) If $\mathbb{E}\tilde D = 2$ ($r = -\gamma$), $\mathbf{m}(t) = e^{-\gamma t}\big(\mathbf{1} + \tau t\,\mathbf{n}\big)$.

In case (1), mean prevalence therefore approaches $e^{rt}$ growth, $r + \gamma$ is the rate of convergence to it, and the prefactor is the initial infective's degree divided by $\mu_{\tilde D - 2}$.

The source calls $r$ "the dominant eigenvalue" and states $\lim_{t\to\infty} e^{-rt}\mathbf{m}(t) = \mu_{\tilde D - 2}^{-1}\mathbf{n}$ without a condition on $\mathbb{E}\tilde D$; both fail when $\mathbb{E}\tilde D < 2$, a case its own Section 7.1 treats ("the case where $r < -\gamma$ (so, from (3.4), $\mu_{\tilde D} < 2$)"). For example, if $p_1 = 1$ then $\tilde p_1 = 1$, $\boldsymbol\Omega = \begin{pmatrix}-\gamma & 0\\ 2\tau & -\gamma-\tau\end{pmatrix}$ on types $\{0,1\}$ has eigenvalues $-\gamma$ and $r = -\gamma - \tau$, and $e^{-rt}\mathbf{m}(t)_1 = 2e^{\tau t} - 1 \to \infty$. This page therefore states the two claims under $\mathbb{E}\tilde D > 2$ and gives the other cases separately.

## Depends on

- [Generation sizes of the branching process](../../../stochastic-epidemic-models/branching-process-approximation-of-early-epidemi/bp-size.md)
- [Mean matrix of the effective-degree process](mean-matrix-of-the-effective-degree-process.md)
- [Eigenvalues of the effective-degree matrix Omega](eigenvalues-of-the-effective-degree-matrix-omega.md)

## Proof depends on

- [Mean matrix of the effective-degree process](mean-matrix-of-the-effective-degree-process.md)
- [Eigenvalues of the effective-degree matrix Omega](eigenvalues-of-the-effective-degree-matrix-omega.md)

## Expansion

Two vectors span an invariant subspace: $\boldsymbol\Omega\mathbf{1} = -\gamma\mathbf{1} + \tau\mathbf{n}$ (every stub use creates one infective) and $\boldsymbol\Omega\mathbf{n} = r\mathbf{n}$ (stubs are consumed at rate $\tau$ per stub and created at rate $\tau(\mathbb{E}\tilde D - 1)$, while recovery removes them at rate $\gamma$). For any matrix with $\mathbf{M}\mathbf{x} = a\mathbf{x} + b\mathbf{y}$ and $\mathbf{M}\mathbf{y} = c\mathbf{y}$ ($a \ne c$), $e^{\mathbf{M}t}\mathbf{x} = e^{at}\mathbf{x} + \frac{b}{a - c}(e^{at} - e^{ct})\mathbf{y}$; with $a = -\gamma$, $b = \tau$, $c = r$ and $r + \gamma = \tau\mu_{\tilde D - 2}$ this gives $\mathbf{m}(t)$ exactly.

## Sources

- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75 (2017), 577–619, <https://doi.org/10.1007/s00285-016-1092-3>. Published version of arXiv:1601.07415, cited next; locators there refer to the arXiv version.
- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", arXiv (2016). Section 3, Eq. (3.16) (mean total number of infectives); the case $\mathbb{E}\tilde D < 2$ in Section 7.1. <https://doi.org/10.48550/arXiv.1601.07415>
