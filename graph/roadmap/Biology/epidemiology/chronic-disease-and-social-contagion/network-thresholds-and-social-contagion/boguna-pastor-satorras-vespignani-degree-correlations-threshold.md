# Boguñá–Pastor-Satorras–Vespignani epidemic threshold under degree correlations

For SIS dynamics on networks with two-point degree correlations, the heterogeneous mean-field epidemic threshold is $1/\Lambda_{\max}$, the reciprocal of the Perron root of the connectivity matrix $C_{kk'}=kP(k'\mid k)$, which reduces to $\langle k\rangle/\langle k^2\rangle$ for uncorrelated networks.

Let a network have degree distribution $P(k)$ on a finite set of degrees $k\in\{1,\dots,k_{\max}\}$ (no isolated nodes) and conditional neighbour-degree distribution $P(k'\mid k)$, $\sum_{k'}P(k'\mid k)=1$, satisfying degree detailed balance $kP(k'\mid k)P(k)=k'P(k\mid k')P(k')$, and let the heterogeneous mean-field SIS model have densities $\rho_k(t)\in[0,1]$, spreading rate $\lambda>0$ and recovery rate one: $\dot\rho_k=-\rho_k+\lambda k(1-\rho_k)\sum_{k'}P(k'\mid k)\rho_{k'}$. Assume $C=(kP(k'\mid k))$ is irreducible on the degrees with $P(k)>0$, so its Perron root $\Lambda_{\max}$ is positive.

**Theorem (Boguñá, Pastor-Satorras and Vespignani, 2003).** Under the hypotheses above, the disease-free state is stable if $\lambda<\lambda_c$ and an endemic state exists if $\lambda>\lambda_c$, where

$$
\lambda_c=\frac{1}{\Lambda_{\max}(C)},\qquad C_{kk'}=k\,P(k'\mid k),
$$

Moreover, using detailed balance, $C$ is similar to a symmetric matrix, and $\Lambda_{\max}\ge\langle k\rangle$ and $\Lambda_{\max}^2\ge\max_kk^2P(k)$; for uncorrelated networks, $P(k'\mid k)=k'P(k')/\langle k\rangle$, the matrix $C$ has rank one and $\Lambda_{\max}=\langle k^2\rangle/\langle k\rangle$. The source argues that for scale-free networks with diverging second moment $\Lambda_{\max}$ diverges for every correlation pattern.

## Depends on

None.

## Proof depends on

- [Heterogeneous mean-field network SIS model](../../../../GraphTheory/social-networks/complex-network-structure-and-cascades/heterogeneous-mean-field-network-sis-model.md)
- [Perron eigenvector of a nonnegative matrix](../../../../Analysis/numerical-analysis/stationary-iterative-methods/regular-splittings-and-m-matrices/perron-eigenvector-of-a-nonnegative-matrix.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Correlated heterogeneous mean-field SIS model and degree detailed balance.
2. Linearization at the disease-free state and the Perron root of the connectivity matrix.
3. Lower bound on the Perron root in terms of degree moments and the vanishing threshold.

## Sources

- [M. Boguñá, R. Pastor-Satorras and A. Vespignani, *Absence of Epidemic Threshold in Scale-Free Networks with Degree Correlations*, Physical Review Letters 90 (2003), 028701](https://doi.org/10.1103/PhysRevLett.90.028701)
