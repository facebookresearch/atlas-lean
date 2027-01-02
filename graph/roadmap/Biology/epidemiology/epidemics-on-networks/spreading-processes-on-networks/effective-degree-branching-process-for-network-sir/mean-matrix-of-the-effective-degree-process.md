# Mean matrix of the effective-degree process

This page is about the expected numbers of infectives of each type in the branching process that approximates the early SIR epidemic on a configuration-model network. It answers which linear equation these means solve as functions of time, and what its solution is.

**Model.** $N$ individuals form a configuration-model network with degree law $p_k = \mathbb{P}(D = k)$, $k \le k_{\max}$, where $D$ is the degree of a typical individual, with mean $\mu_D$ and size-biased law $\tilde p_k = k p_k/\mu_D$ (the degree $\tilde D$ of a neighbor). Infectives recover at rate $\gamma$ and transmit along each edge to a susceptible neighbor at rate $\tau$. Building the network as the epidemic progresses, an infective of type $k$ is one with $k$ unpaired stubs. For large $N$ the early epidemic is a continuous-time multitype branching process $\mathbf{Z}(t) = (Z_k(t))_{k \le k_{\max}}$: a type-$k$ individual recovers at rate $\gamma$, and at rate $\tau k$ it uses a stub, becoming type $k-1$ and creating a new infective of type $l$ with probability $\tilde p_{l+1}$ (its remaining stubs). Types range over $\{0, 1, \dots, k_{\max}\}$, and $\tilde p_{k_{\max}+1} = 0$.

**Notation.** For types $i$ and $j$, $Z^{(i)}_j(t)$ is the number of type-$j$ individuals alive at time $t$ when the process starts from one individual of type $i$. $\delta_{l,k}$ is the Kronecker delta (1 if $l = k$, 0 otherwise), $\mathbf{I}$ is the $(k_{\max}+1) \times (k_{\max}+1)$ identity matrix, $\mathbf{M}'$ is the derivative of $\mathbf{M}(t)$ in $t$, and $e^{\boldsymbol\Omega t} = \sum_{j \ge 0} t^j \boldsymbol\Omega^j / j!$ is the matrix exponential.

**Lemma.** The mean matrix $\mathbf{M}(t) = [\mathbb{E}Z^{(i)}_j(t)]$ satisfies $\mathbf{M}' = \mathbf{M}\boldsymbol\Omega$, $\mathbf{M}(0) = \mathbf{I}$, with $\Omega_{l,k} = \tau l(\tilde p_{k+1} + \delta_{l,k+1}) - (\gamma + \tau l)\delta_{l,k}$, so $\mathbf{M}(t) = e^{\boldsymbol\Omega t}$, where $l, k \in \{0, 1, \dots, k_{\max}\}$.

## Depends on

- [Generation sizes of the branching process](../../../stochastic-epidemic-models/branching-process-approximation-of-early-epidemi/bp-size.md)

## Proof depends on

None.

## Sources

- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75 (2017), 577–619, <https://doi.org/10.1007/s00285-016-1092-3>. Published version of arXiv:1601.07415, cited next; locators there refer to the arXiv version.
- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", arXiv (2016). Section 2 (model, effective-degree construction, branching process), Section 3 (the mean equations (3.1)–(3.4)), the forward equation for $\mathbf{M}(t)$ and its solution $\mathbf{M}(t) = e^{\boldsymbol\Omega t}$. <https://doi.org/10.48550/arXiv.1601.07415>
