# Evans-Kenyon-Peres-Schulman theorem on broadcasting on trees

On an infinite tree, a uniform bit broadcast from the root through independent binary symmetric channels with flip probability $\varepsilon$ can be recovered from far-away vertices if $(1-2\varepsilon)^2\,\mathrm{br}(T)>1$ and cannot if $(1-2\varepsilon)^2\,\mathrm{br}(T)<1$, where $\mathrm{br}(T)$ is the branching number.

Let $T$ be an infinite, locally finite tree rooted at $\rho$, let $L_n$ be the set of vertices at distance $n$ from $\rho$, and let $\mathrm{br}(T)$ be its branching number. Fix $\varepsilon\in(0,\tfrac12)$. Draw $\sigma_\rho$ uniform on $\{-1,+1\}$ and, independently along each edge $(u,v)$ directed away from $\rho$, set $\sigma_v=\sigma_u$ with probability $1-\varepsilon$ and $\sigma_v=-\sigma_u$ otherwise. Write $\mathbb P^{\pm}_n$ for the conditional law of $\sigma_{L_n}$ given $\sigma_\rho=\pm1$. Reconstruction is solvable if $\liminf_{n\to\infty}\lVert\mathbb P^{+}_n-\mathbb P^{-}_n\rVert_{\mathrm{TV}}>0$.

**Theorem (Evans–Kenyon–Peres–Schulman, 2000).** Under the hypotheses above, reconstruction is solvable whenever $(1-2\varepsilon)^2\,\mathrm{br}(T)>1$, and it is not solvable whenever $(1-2\varepsilon)^2\,\mathrm{br}(T)<1$:

$$
(1-2\varepsilon)^2\,\mathrm{br}(T)>1\ \implies\ \liminf_{n\to\infty}\lVert\mathbb P^{+}_n-\mathbb P^{-}_n\rVert_{\mathrm{TV}}>0,\qquad (1-2\varepsilon)^2\,\mathrm{br}(T)<1\ \implies\ \lim_{n\to\infty}\lVert\mathbb P^{+}_n-\mathbb P^{-}_n\rVert_{\mathrm{TV}}=0.
$$

Reconstruction solvability is equivalent to non-extremality of the free-boundary Ising Gibbs measure on $T$ with $\varepsilon=1/(1+e^{2\beta})$. In the critical case $(1-2\varepsilon)^2\,\mathrm{br}(T)=1$ the branching number alone does not decide reconstruction: finer information about $T$, such as the energy of critical flows, is needed.

## Depends on

None.

## Proof depends on

- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Binary symmetric channel broadcast on a locally finite tree and the branching number br(T).
2. Reconstruction above threshold via the majority/linear estimator and second-moment bounds (Kesten-Stigum direction).
3. Non-reconstruction below threshold via electrical-network/percolation bounds on mutual information; equivalence with extremality of the free Ising state.

## Sources

- [W. Evans, C. Kenyon, Y. Peres and L. J. Schulman, *Broadcasting on trees and the Ising model*, The Annals of Applied Probability (2000)](https://doi.org/10.1214/aoap/1019487349)
