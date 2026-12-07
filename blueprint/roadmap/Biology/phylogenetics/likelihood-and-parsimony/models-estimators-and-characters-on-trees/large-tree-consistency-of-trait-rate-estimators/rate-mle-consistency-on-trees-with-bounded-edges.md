# Rate MLE consistency on trees with bounded edges

This page asks whether the maximum likelihood estimator of the transition rate of a binary trait under the two-state symmetric model converges to the true rate in the large-tree limit. The trees in question have all edge lengths between two fixed positive bounds.

**Model.** A binary trait evolves along a rooted bifurcating (binary) phylogenetic tree $\mathcal T$ with $n$ leaves and edge lengths $t_e$ by a continuous-time Markov chain on $\{0,1\}$ with equal rates $0\to1$ and $1\to0$, both equal to the unknown transition rate $\mu^\ast\in[\underline\mu,\overline\mu]\subset(0,\infty)$, started from its stationary distribution; along an edge of length $t$ the trait changes with probability $\frac12(1-e^{-2\mu t})$. Only the leaf states $\mathbf Y$ are observed, and $\hat\mu$ maximizes the log-likelihood $\ell_{\mathcal T,\mu}(\mathbf Y)$ over $[\underline\mu,\overline\mu]$. Traits at different leaves are dependent through shared ancestry, so classical i.i.d. MLE theory does not apply. The *large-tree limit* lets $n\to\infty$ with all leaves observed.

**Consistency.** The MLE $\hat\mu$ is *consistent* if it converges to the true rate $\mu^\ast$ in the large-tree limit, that is, as the trait values of more species are observed.

**Bounded edges.** The edge lengths of $\mathcal T$ are *bounded above and below* if there are constants $0<\underline e\le\overline e<\infty$, the same for every $n$, such that $\underline e\le t_e\le\overline e$ for every edge $e$ of $\mathcal T$.

**Theorem.** The MLE is consistent if the edge lengths are bounded above and below.

## Sources

- Lam Si Tung Ho, Vu Dinh, Frederick A. Matsen, Marc A. Suchard, "On the convergence of the maximum likelihood estimator for the transition rate under a 2-state symmetric model", arXiv:1903.03919: Theorem 2 (Trees with bounded edges). <https://doi.org/10.48550/arXiv.1903.03919> Published version: Journal of Mathematical Biology 80 (2020) 1119–1138, <https://doi.org/10.1007/s00285-019-01453-1>.
