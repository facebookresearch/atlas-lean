# Morse Relations for Critical Points of Crystal Electron Densities

For a smooth triply periodic electron density whose critical points are non-degenerate, the numbers of nuclear, bond, ring and cage critical points per unit cell satisfy $n - b + r - c = 0$ and the Morse inequalities $c \ge 1$, $r \ge 3$, $b \ge 3$, $n \ge 1$.

Let $\Lambda \subset \mathbb{R}^3$ be a lattice of rank $3$ and let $\rho \in C^2(\mathbb{R}^3)$ be real valued and $\Lambda$-periodic, so that $\rho$ descends to a function on the $3$-torus $\mathbb{T}^3 = \mathbb{R}^3 / \Lambda$. Assume every critical point of $\rho$ is non-degenerate, meaning the Hessian is invertible wherever $\nabla \rho = 0$. Then $\rho$ has finitely many critical points modulo $\Lambda$, that is, finitely many in a unit cell. Count them modulo $\Lambda$ according to the number of negative Hessian eigenvalues: $n$ with three (nuclear maxima), $b$ with two (bond points), $r$ with one (ring points) and $c$ with none (cage minima).

**Theorem.** Under these hypotheses

$$
n - b + r - c = 0,
$$

and the strong Morse inequalities hold:

$$
c \ge 1, \qquad r - c \ge 2, \qquad b - r + c \ge 1 .
$$

In particular $c \ge 1$, $r \ge 3$, $b \ge 3$ and $n \ge 1$.

## Context

These relations constrain the topology of crystalline charge densities and are routinely used to verify that a search for critical points in a unit cell is complete. All-electron densities have nuclear cusps; the statement applies to smooth model densities and to the true density once nuclear cusps are counted as maxima.

## Depends on

None.

## Proof depends on

None.

## Expansion

On the closed manifold $\mathbb{T}^3$, a function with non-degenerate critical points is a Morse function, and the Morse index of a critical point equals its number of negative Hessian eigenvalues, so $c, r, b, n$ are the numbers of critical points of index $0, 1, 2, 3$. The Betti numbers of $\mathbb{T}^3$ are $1, 3, 3, 1$ by the Kunneth formula. The weak Morse equality gives $c - r + b - n = \chi(\mathbb{T}^3) = 0$, and the strong Morse inequalities $\sum_{i \le k} (-1)^{k-i} C_i \ge \sum_{i \le k} (-1)^{k-i} \beta_i$ for $k = 0, 1, 2$ give the three displayed inequalities. Adding consecutive inequalities and using the equality yields $r \ge 3$, $b \ge 3$ and $n \ge 1$; the weak inequalities $C_i \ge \beta_i$ give the same lower bounds directly. Prerequisites are the Morse lemma, the handle decomposition of a closed manifold attached to a Morse function, the resulting Morse inequalities, and the homology of the $3$-torus.

## Sources

- [J. Milnor, Morse Theory, Annals of Mathematics Studies 51, Princeton University Press (1963), Sect. 5](https://doi.org/10.1515/9781400881802)
- [R. F. W. Bader, Atoms in Molecules: A Quantum Theory, Clarendon Press, Oxford (1990), Ch. 2](https://global.oup.com/academic/product/atoms-in-molecules-9780198558651)
