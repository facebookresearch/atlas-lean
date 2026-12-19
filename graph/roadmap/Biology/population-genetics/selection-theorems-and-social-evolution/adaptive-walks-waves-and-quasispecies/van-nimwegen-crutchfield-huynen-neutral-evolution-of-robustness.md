# van Nimwegen–Crutchfield–Huynen neutral evolution of mutational robustness

For a population evolving on a neutral network of genotypes, the equilibrium distribution over the network is the principal eigenvector of its adjacency matrix and the population's mean neutrality equals the spectral radius divided by the number of mutational neighbours, exceeding the network average, so mutational robustness evolves without direct selection.

Let genotypes be sequences of length $L$ over an alphabet of size $A$, each with $(A-1)L$ one-mutant neighbours, let a connected set $G$ of genotypes (the neutral network) have fitness $1$ and all others fitness $0$, with adjacency matrix $\mathcal A$ on $G$, and let an infinite population evolve by selection and point mutation at rate $\mu$ per site with $\mu L$ small.

**Theorem (van Nimwegen, Crutchfield and Huynen, 1999).** Under the hypotheses above, the equilibrium distribution of the population on $G$ is the normalised Perron eigenvector of $\mathcal A$, and the average neutrality of the population equals

$$
\langle d \rangle_{\mathrm{pop}} = \frac{\rho(\mathcal A)}{(A-1)L} \ \ge\ \frac{\bar d_G}{(A-1)L},
$$

where $\rho(\mathcal A)$ is the spectral radius and $\bar d_G$ the mean degree of $G$; equality holds only for regular networks, so populations concentrate on highly connected, mutationally robust parts of the network.

## Depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Quasispecies on a neutral network.
2. Reduction to the adjacency matrix eigenproblem.
3. Population neutrality as normalised spectral radius.

## Sources

- [E. van Nimwegen, J. P. Crutchfield and M. Huynen, *Neutral evolution of mutational robustness*, Proc. Natl. Acad. Sci. USA 96 (1999), 9716–9720](https://doi.org/10.1073/pnas.96.17.9716)
