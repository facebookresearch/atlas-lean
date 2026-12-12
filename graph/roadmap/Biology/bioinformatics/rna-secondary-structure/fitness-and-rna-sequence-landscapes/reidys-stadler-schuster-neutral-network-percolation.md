# Reidys–Stadler–Schuster neutral network percolation threshold theorem

This node covers the random-graph percolation theorem of C. Reidys, P. F. Stadler, and P. Schuster (1997) for neutral networks in RNA sequence–structure genotype–phenotype maps. Model the neutral network of a fixed RNA secondary structure (having $n_u$ unpaired bases and $n_p$ base pairs, with unpaired alphabet size $\kappa_1 = 4$ and base-pair alphabet size $\kappa_2 = 6$) as an induced random subgraph $\Gamma_n(\lambda)$ of the generalized Hamming graph $Q_\kappa^n$ obtained by independently retaining each vertex with probability $\lambda \in (0, 1)$ (representing the mean fraction of neutral point mutations). Reidys, Stadler, and Schuster proved that as $n \to \infty$, the connectivity and giant-component percolation of $\Gamma_n(\lambda)$ undergo a sharp phase transition at the critical neutrality threshold

$$
\lambda^*(\kappa) = 1 - \kappa^{-1/(\kappa - 1)},
$$

so for $\lambda > \lambda^*(\kappa)$ the neutral network is almost surely connected (or possesses a unique giant percolating component spanning sequence space), whereas for $\lambda < \lambda^*(\kappa)$ it fragments into small disconnected neutral islands.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of generalized Hamming graphs $Q_\kappa^n$, compatible RNA sequence subgraphs (product of unpaired and paired Hamming graphs), and site-percolation neutral network model $\Gamma_n(\lambda)$.
2. Proof of the threshold $\lambda^*(\kappa) = 1 - \kappa^{-1/(\kappa-1)}$ separating disconnected fragmentation from percolation / almost-sure connectivity as $n \to \infty$.
3. Extension to the product graph $Q_4^{n_u} \times Q_6^{n_p}$ for RNA secondary structures and density (covering) of neutral networks in sequence space.

## Sources

- C. Reidys, P. F. Stadler, and P. Schuster, "Generic properties of combinatory maps: neutral networks of RNA secondary structures", *Bulletin of Mathematical Biology* 59 (1997), 339–397.
