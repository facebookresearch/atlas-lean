# Toric steady states and explicit parametrization for n-site phosphorylation

Fix the [n-site phosphorylation network](n-site-phosphorylation-network.md), with positive integer $n$ and strictly positive reaction-rate vector $\kappa\in\mathbb{R}_{>0}^{6n}$. Use its species order, the [matrix](n-site-phosphorylation-sigma-matrix.md) $\Sigma_n$, the [determinant data](n-site-phosphorylation-determinants.md) $D$ and $D_{\ell(j)}$, the [complex blocks](n-site-phosphorylation-complex-partition.md) $I_1,\dots,I_{n+2}$, and the [determinant and canonical vectors](n-site-phosphorylation-determinant-vectors.md) $b^1,\dots,b^n,e_{n+1},e_{2n+2}$. A steady state means a zero of the network's [mass-action vector field](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md).

**Theorem.** The system has toric steady states. Its steady-state locus has dimension $3$ and has the following parametrization, in the stated species order:

$$
\mathbb{R}^3\longrightarrow\mathbb{R}^{3n+3}
$$

$$
(t_1,t_2,t_3)\longmapsto
\left(
t_3,\quad
\frac{D_{2n+3}}{D_1}t_1t_3,\quad\dots,\quad
\frac{D_{2n+3}}{D_1}\dots\frac{D_{3n+2}}{D_n}t_1^nt_3,\quad
\frac{D_{n+2}}{D_1}t_1t_2t_3,\quad\dots,
\frac{D_{n+2}}{D_1}\dots\frac{D_{2n+1}}{D_n}t_1^nt_2t_3,\quad
\frac{D}{D_1}t_1t_2t_3,\quad\dots,\quad
\frac{D}{D_n}\frac{D_{2n+3}}{D_1}\dots
\frac{D_{3n+1}}{D_{n-1}}t_1^nt_2t_3,\quad
t_1t_2,\quad t_2
\right).
$$

The partition and the kernel basis

$$
\lbrace b^1,\dots,b^n\rbrace\cup\lbrace e_{n+1},e_{2n+2}\rbrace
$$

of $\ker\Sigma_n$ satisfy the [block-supported kernel-basis condition](../reaction-network-structure/disguised-toric-locus/toric-steady-states/condition31.md). The nonzero entries of each basis vector [have the same sign](../reaction-network-structure/disguised-toric-locus/toric-steady-states/condition34.md), and the [logarithmic binomial system of the blocks has a real solution](../reaction-network-structure/disguised-toric-locus/toric-steady-states/condition36.md). An explicit positive steady state is

$$
\tilde{x}=\left(
1,\quad
\frac{D_{2n+3}}{D_1},\quad\dots,\quad
\frac{D_{2n+3}}{D_1}\dots\frac{D_{3n+2}}{D_n},\quad
\frac{D_{n+2}}{D_1},\quad\dots,
\frac{D_{n+2}}{D_1}\dots\frac{D_{2n+1}}{D_n},\quad
\frac{D}{D_1},\quad\dots,\quad
\frac{D}{D_n}\frac{D_{2n+3}}{D_1}\dots
\frac{D_{3n+1}}{D_{n-1}},\quad1,\quad1
\right).
$$

## Depends on

- [The n-site phosphorylation network](n-site-phosphorylation-network.md)
- [Complex-to-species rate matrix of the n-site phosphorylation system](n-site-phosphorylation-sigma-matrix.md)
- [Reduced matrices for the n-site phosphorylation system](n-site-phosphorylation-reduced-matrices.md)
- [Determinant data for the n-site phosphorylation system](n-site-phosphorylation-determinants.md)
- [Complex blocks for the n-site phosphorylation system](n-site-phosphorylation-complex-partition.md)
- [Determinant vectors for the n-site phosphorylation system](n-site-phosphorylation-determinant-vectors.md)
- [Mass Action Field](../reaction-network-structure/disguised-toric-locus/toric-steady-states/mass-action-field.md)
- [Toric Steady State Ideal](../reaction-network-structure/disguised-toric-locus/toric-dynamical-systems/toric-steady-state-ideal.md)
- [Condition 3.1](../reaction-network-structure/disguised-toric-locus/toric-steady-states/condition31.md)
- [Condition 3.4](../reaction-network-structure/disguised-toric-locus/toric-steady-states/condition34.md)
- [Condition 3.6](../reaction-network-structure/disguised-toric-locus/toric-steady-states/condition36.md)

## Proof depends on

- [Existence of positive toric steady states](../reaction-network-structure/disguised-toric-locus/toric-steady-states/binomial-steady-state-ideals-and-toric-parametrization.md)
- [Monomial parametrization of the positive steady states](../reaction-network-structure/disguised-toric-locus/toric-steady-states/pos-solutions-eq-monomial-image.md)

## Expansion

1. Define that a mass-action system has toric steady states: its steady-state ideal is a binomial ideal admitting real zeros.
2. Prove that $D$, $D_j$, $D_{n+j+1}$ and $D_{2n+j+2}$ are nonzero and have the same sign for $1\leq j\leq n$ (Section 4.3).
3. Prove that $\lbrace b^1,\dots,b^n\rbrace\cup\lbrace e_{n+1},e_{2n+2}\rbrace$ is a basis of $\ker\Sigma_n$ (Section 4.3).

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, Sections 4.1–4.2 and Theorem 4.3; proof steps in Section 4.3. <https://doi.org/10.1007/s11538-011-9685-x>
