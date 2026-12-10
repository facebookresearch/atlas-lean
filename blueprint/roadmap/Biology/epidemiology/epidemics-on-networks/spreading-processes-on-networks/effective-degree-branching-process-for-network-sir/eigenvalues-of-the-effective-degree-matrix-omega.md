# Eigenvalues of the effective-degree matrix Omega

This page is about the spectrum of the matrix $\boldsymbol\Omega$ that drives the means of the effective-degree branching process approximating an SIR epidemic on a configuration-model network. It answers what the eigenvalues of $\boldsymbol\Omega$ are in terms of the rates and the degree law.

**Setting.** A configuration-model network has degree law $p_k = \mathbb{P}(D = k)$, $k \le k_{\max}$, where $D$ is the degree of a typical individual, with mean $\mu_D$ and size-biased law $\tilde p_k = k p_k/\mu_D$ (the degree $\tilde D$ of a neighbor); $\tilde p_{k_{\max}+1} = 0$. Infectives recover at rate $\gamma$ and transmit along each edge to a susceptible neighbor at rate $\tau$, and an infective of type $k$ is one with $k$ unpaired stubs, $k \in \{0, 1, \dots, k_{\max}\}$. For a random variable $X$, $\mu_X = \mathbb{E}X$, so $\mu_{\tilde D - 2} = \mathbb{E}\tilde D - 2$. $\boldsymbol\Omega$ is the $(k_{\max}+1) \times (k_{\max}+1)$ matrix with entries $\Omega_{l,k} = \tau l(\tilde p_{k+1} + \delta_{l,k+1}) - (\gamma + \tau l)\delta_{l,k}$ for $l, k \in \{0, \dots, k_{\max}\}$, where $\delta_{l,k}$ is the Kronecker delta (1 if $l = k$, 0 otherwise).

**Lemma.** The eigenvalues of $\boldsymbol\Omega$ are $-\gamma - i\tau$ for $i \in \{0, 2, 3, \dots, k_{\max}\}$ and $r = \tau\big(\mathbb{E}[\tilde D] - 2\big) - \gamma = \tau\mu_{\tilde D - 2} - \gamma$.

The eigenvalue $r$ is called the real-time (Malthusian) growth rate.

## Depends on

None.

## Proof depends on

None.

## Expansion

Two vectors span an invariant subspace. Let $\mathbf{n} = (k)_k$ be the vector of types and $\mathbf{1}$ the vector of ones. Then $\boldsymbol\Omega\mathbf{1} = -\gamma\mathbf{1} + \tau\mathbf{n}$ (every stub use creates one infective) and $\boldsymbol\Omega\mathbf{n} = r\mathbf{n}$ (stubs are consumed at rate $\tau$ per stub and created at rate $\tau(\mathbb{E}\tilde D - 1)$, while recovery removes them at rate $\gamma$).

## Sources

- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75 (2017), 577–619, <https://doi.org/10.1007/s00285-016-1092-3>. Published version of arXiv:1601.07415, cited next; locators there refer to the arXiv version.
- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", arXiv (2016). Section 3, Eq. (3.3) (eigenvalues of $\boldsymbol\Omega$), proved in Appendix B. <https://doi.org/10.48550/arXiv.1601.07415>
