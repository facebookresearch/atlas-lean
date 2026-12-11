# Finite-dimensional piecewise-constant conductivity class

Restricting conductivities to a finite partition of $\Omega$ into $N$ known Lipschitz subdomains with constant conductivity values on each region defines a compact finite-dimensional admissible class in which exponential instability is replaced by conditional Lipschitz stability.

Let $d \ge 3$ and let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary (with uniform Lipschitz constants $r_0, L > 0$). Fix an integer $N \ge 1$, ellipticity constant $\lambda \ge 1$, Hölder regularity $\alpha \in (0, 1)$, and a partition $\overline{\Omega} = \bigcup_{j=1}^N \overline{D_j}$ into $N$ pairwise disjoint nonempty open connected Lipschitz subdomains $D_1, \dots, D_N \subset \Omega$ such that:

1. $\partial D_1$ shares a $C^{1,\alpha}$ boundary patch $\Sigma_0 \subset \partial\Omega$ of positive radius; and
2. for every $j \in \{2, \dots, N\}$, there exists a chain $D_{i_1}, \dots, D_{i_k} = D_j$ ($i_1 = 1$) in which each consecutive pair $\partial D_{i_r} \cap \partial D_{i_{r+1}}$ contains a flat or $C^{1, \alpha}$ interface patch of bounded $C^{1, \alpha}$ norm and uniform radius $r_0$ disjoint from the remaining subdomains.

The **piecewise-constant admissible conductivity class** is

$$
\mathcal{A}\bigl(\lambda, \{D_j\}_{j=1}^N\bigr) := \left\{ \gamma = \sum_{j=1}^N \gamma_j \mathbf{1}_{D_j} : \gamma_j \in [\lambda^{-1}, \lambda] \text{ for all } j = 1, \dots, N \right\} \subset L^\infty(\Omega).
$$

Equipped with the $L^\infty(\Omega)$ norm, $\mathcal{A}(\lambda, \{D_j\}_{j=1}^N)$ is isometric to the compact hypercube $[\lambda^{-1}, \lambda]^N \subset \mathbb{R}^N$ with the $\ell^\infty$ (max) norm.

## Depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)

## Proof depends on

None.

## Sources

- G. Alessandrini and S. Vessella, [*Lipschitz stability for the inverse conductivity problem*](https://doi.org/10.1016/j.aam.2004.12.002), Adv. in Appl. Math. 35(2) (2005), 207–241: Section 2.
