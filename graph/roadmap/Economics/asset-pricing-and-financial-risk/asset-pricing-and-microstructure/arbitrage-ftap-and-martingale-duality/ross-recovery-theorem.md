# Ross recovery theorem

In a finite-state, time-homogeneous Markov economy with an irreducible matrix of one-period state prices and a transition-independent pricing kernel, the physical transition probabilities, the kernel and the discount factor are uniquely recovered from state prices via the Perron-Frobenius eigenvector.

**Setting.** States are $1,\dots,n$. Let $A=(a_{ij})$ be the nonnegative irreducible matrix of state prices, $a_{ij}$ being the price in state $i$ of one unit paid if the next state is $j$. Let $F=(f_{ij})$ be the physical transition matrix (row-stochastic) and $\phi_{ij}>0$ the one-period [stochastic discount factor](../equilibrium-asset-pricing-and-sdf/stochastic-discount-factor.md) from $i$ to $j$, so that $a_{ij}=\phi_{ij}f_{ij}$. The kernel is transition independent: there are $\delta>0$ and $z\in(0,\infty)^n$ with

$$
\phi_{ij}=\delta\,\frac{z_j}{z_i}\qquad(1\le i,j\le n).
$$

**Theorem (Ross 2015).** Under these assumptions $x=(1/z_1,\dots,1/z_n)^\top$ is a strictly positive eigenvector, $Ax=\delta x$, and $\delta$ is the Perron-Frobenius root of $A$. Since $A$ is irreducible, its positive eigenvector is unique up to scale, so

$$
f_{ij}=\frac{1}{\delta}\,a_{ij}\,\frac{x_j}{x_i},\qquad \phi_{ij}=\delta\,\frac{x_i}{x_j}
$$

are uniquely determined by $A$.

## Depends on

- [Stochastic discount factor](../equilibrium-asset-pricing-and-sdf/stochastic-discount-factor.md)

## Proof depends on

- [Stochastic discount factor](../equilibrium-asset-pricing-and-sdf/stochastic-discount-factor.md)

## Sources

- [Ross, The recovery theorem (2015)](https://doi.org/10.1111/jofi.12092)
