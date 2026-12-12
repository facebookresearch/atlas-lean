# Colizza–Vespignani global invasion threshold in metapopulation networks

In a metapopulation network where subpopulations exchange travellers, a local epidemic with $R_0>1$ spreads globally, in the near-threshold branching approximation, only if a subpopulation-level reproduction number $R_*$ combining mobility, local attack rate and degree heterogeneity exceeds one.

Let subpopulations sit on an uncorrelated network with degree distribution $P(k)$, $\langle k\rangle>0$ and $\langle k^2\rangle<\infty$, let each individual leave its subpopulation at total rate $p>0$, choosing one of its $k$ links uniformly, so that a subpopulation of degree $k$ has stationary size $N_k=k\bar N/\langle k\rangle$ with mean size $\bar N$, and let local SIR dynamics have $R_0>1$, recovery rate $\mu>0$ and final attack rate $\alpha\in(0,1)$. A subpopulation of degree $k$ then sends on average $\lambda=p\alpha\bar N/(\mu\langle k\rangle)$ infectious travellers along each link during its outbreak.

**Theorem (Colizza and Vespignani, 2007).** Under the hypotheses above, in the tree-like branching approximation at the subpopulation level, linearized for small $\lambda$ and with the seeding probability $1-R_0^{-\lambda}$ approximated by $\lambda(1-1/R_0)$ as near threshold, the expected number of subpopulations invaded per invaded subpopulation is

$$
R_*=\frac{\langle k^2\rangle-\langle k\rangle}{\langle k\rangle^2}\;\frac{p\,\bar N\,\alpha}{\mu}\Bigl(1-\frac{1}{R_0}\Bigr),
$$

and within this approximation global invasion occurs with positive probability if and only if $R_*>1$, so global spread requires mobility above a critical rate even when $R_0>1$, and degree heterogeneity lowers that critical rate.

## Depends on

None.

## Proof depends on

- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reaction-diffusion metapopulation model with local SIR dynamics and travel.
2. Number of infectious travellers exported during a local outbreak and the seeding probability.
3. Subpopulation branching process on a tree-like network and the invasion threshold $R_*$.

## Sources

- [V. Colizza and A. Vespignani, *Invasion Threshold in Heterogeneous Metapopulation Networks*, Physical Review Letters 99 (2007), 148701](https://doi.org/10.1103/PhysRevLett.99.148701)
