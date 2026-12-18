# Etheridge-Freeman-Straulino Brownian net limit of genealogies in the spatial Lambda-Fleming-Viot process with selection

For the one-dimensional SLFV with selection and impact $1$, the rescaled set of potential ancestral lineages converges to a Brownian net, with drift and diffusion constants determined by the selection parameter and the radius law.

Let $\mu$ be a finite measure on $(0,R]$, and consider the one-dimensional spatial $\Lambda$-Fleming-Viot process with selection driven by events of intensity $dx \otimes dt \otimes \mu(dr)$ with impact $\upsilon = 1$, each event being neutral with probability $1 - s$ (one parent) or selective with probability $s$ (two potential parents). Its dual is a system of branching and coalescing potential ancestral lineages. At stage $n$ use intensity $n^{1/2}dx \otimes n\,dt \otimes \mu_n(dr)$ with $\mu_n(A) = \mu(n^{1/2}A)$ and $s_n = \alpha/\sqrt n$ for a fixed $\alpha \in (0,\infty)$. For increasing, locally finite, eventually dense sets $D_n \subset \mathbb R^2$ let $P^\uparrow_n(D_n)$ be the closure of the set of potential ancestral lineages of the points of $D_n$, augmented by the boundary paths, as a compact subset of the path space $M$ with the Hausdorff metric $K(M)$.

**Theorem (Etheridge, Freeman and Straulino, 2017).** With $\upsilon = 1$, as $n \to \infty$, $P^\uparrow_n(D_n)$ converges weakly in $K(M)$ to the Brownian net $\mathcal N$ with drift $\zeta$ and diffusion constant $\xi$, where

$$
\zeta = \frac23\,\alpha\int_0^R r^2\,\mu(dr), \qquad \xi^2 = \frac49\int_0^R r^3\,\mu(dr).
$$

The condition $\upsilon = 1$ ensures that lineages cannot cross, which the proof uses; the case $\upsilon \lt 1$ is not covered by the theorem, although heuristics and simulations in the source suggest a nontrivial limit there too. The path space $M$ carries a generalised Skorokhod metric for càdlàg paths with different starting times, so the convergence includes the jumps of the prelimiting lineages.

## Depends on

- [Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-under-int-u-r-d-zeta-infinity.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [Lineages of the spatial Λ-Fleming–Viot model with bounded event radius](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-bounded-radius-and-finite-eve.md)
- [Coalescing random walks dual to the voter model on a finite graph](../../../coalescent-theory/structured-coalescent/coalescing-random-walks-dual-to-the-voter-moran.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The spatial $\Lambda$-Fleming-Viot process with selection, its branching-coalescing dual and the diffusive rescaling with $s_n = \alpha/\sqrt n$.
2. The space $M$ of càdlàg paths with starting times, its pseudo-metric $d_M$, and the space $K(M)$ of compact sets with the Hausdorff metric.
3. Verification of convergence criteria for the Brownian net: dual systems, convergence of left-right coalescing paths, meeting times and no entry into wedges, with the constants $\zeta$ and $\xi$.

## Sources

- [Etheridge, Freeman and Straulino, *The Brownian net and selection in the spatial Lambda-Fleming-Viot process*, Electronic Journal of Probability (2017)](https://doi.org/10.1214/17-EJP61)
