# Lupu's coupling of cable-graph loop-soup clusters with the Gaussian free field

On any finite cable graph $\widetilde{G}$ at critical intensity parameter $\alpha = 1/2$ (central charge $c = 2\alpha = 1$), the connected clusters of the cable-graph Brownian loop soup coincide identically with the sign clusters of the cable-graph Gaussian free field, with independent uniform $\pm 1$ signs on distinct clusters.

Let $\widetilde{G}$ be the cable graph of a finite connected weighted graph $G = (V, E, c)$ with nonempty boundary $\partial V \subsetneq V$. Let $\widetilde{\mathcal{L}}_{1/2}$ be the cable-graph Brownian loop soup on $\widetilde{G} \setminus \partial V$ at the critical intensity parameter $\alpha = 1/2$ (corresponding to central charge $c = 2\alpha = 1$ in the Sheffield–Werner normalization), with continuous occupation-time field $\tilde{L}(\widetilde{\mathcal{L}}_{1/2}) = (\tilde{L}_u(\widetilde{\mathcal{L}}_{1/2}))_{u \in \widetilde{G}}$.

Let $\mathcal{C}(\widetilde{\mathcal{L}}_{1/2})$ denote the collection of connected components (clusters) of the union of all loops in $\widetilde{\mathcal{L}}_{1/2}$ inside $\widetilde{G} \setminus \partial V$. Assign to each cluster $C \in \mathcal{C}(\widetilde{\mathcal{L}}_{1/2})$ an independent symmetric Rademacher sign $\sigma_C \in \{-1, +1\}$ ($\mathbb{P}(\sigma_C = +1) = \mathbb{P}(\sigma_C = -1) = 1/2$), independent of $\widetilde{\mathcal{L}}_{1/2}$, and define the continuous signed field on $\widetilde{G}$ by

$$
\tilde{\varphi}(u) := \begin{cases} \sigma_C \sqrt{2\,\tilde{L}_u(\widetilde{\mathcal{L}}_{1/2})} & \text{if } u \in C \in \mathcal{C}(\widetilde{\mathcal{L}}_{1/2}), \\ 0 & \text{if } u \notin \bigcup_{C \in \mathcal{C}(\widetilde{\mathcal{L}}_{1/2})} C. \end{cases}
$$

Then:

1. **Exact GFF law:** The resulting continuous field $(\tilde{\varphi}(u))_{u \in \widetilde{G}}$ has the exact law of the zero-boundary cable-graph Gaussian free field on $\widetilde{G}$.
2. **Cluster identity:** Almost surely, the loop-soup clusters $\mathcal{C}(\widetilde{\mathcal{L}}_{1/2})$ are identical to the sign clusters (connected components of $\{u \in \widetilde{G} \setminus \partial V : \tilde{\varphi}(u) \ne 0\}$) of $\tilde{\varphi}$, and on every discrete edge $\{x, y\} \in E$ the event that $x$ and $y$ lie in the same loop-soup cluster equals the event that $\tilde{\varphi}$ does not vanish on the cable $I_{\{x, y\}}$.

## Depends on

- [Cable-graph Gaussian free field and cable-graph Brownian loop soup](cable-graph-gff-and-loop-soup.md)
- [Domain Markov property of the discrete GFF](../gaussian-free-field/dgff-domain-markov-property.md)

## Proof depends on

- [Cable-graph Gaussian free field and cable-graph Brownian loop soup](cable-graph-gff-and-loop-soup.md)
- [Domain Markov property of the discrete GFF](../gaussian-free-field/dgff-domain-markov-property.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Sources

- T. Lupu, *From loop clusters and random interlacements to the free field*, Ann. Probab. 44 (2016), 2117–2146, [Project Euclid](https://doi.org/10.1214/15-AOP1019), Proposition 2.1 and Sections 2 and 4.
- W. Werner and E. Powell, *Lecture Notes on the Gaussian Free Field*, Cours Spécialisés 28, Société Mathématique de France (2021), [SMF](https://smf.emath.fr/publications/lecture-notes-gaussian-free-field), Chapter 2.
