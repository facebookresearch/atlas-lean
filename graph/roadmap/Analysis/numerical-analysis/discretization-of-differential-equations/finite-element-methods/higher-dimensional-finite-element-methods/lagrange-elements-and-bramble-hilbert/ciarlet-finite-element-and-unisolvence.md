# Ciarlet finite element triple and unisolvence

In Ciarlet's abstract framework, a finite element is a triple $(K, P, \Sigma)$ consisting of a geometric cell, a finite-dimensional local function space, and a unisolvent set of linear degrees of freedom.

Let $d \ge 1$. A Ciarlet finite element is a triple $(K, P, \Sigma)$ where:

1. $K \subset \mathbb{R}^d$ is a bounded closed subset with nonempty interior and piecewise smooth (Lipschitz) boundary;
2. $P$ is a finite-dimensional vector space of real-valued (or vector-valued) functions defined on $K$;
3. $\Sigma = \{\sigma_1, \dots, \sigma_m\}$ is a finite set of linear functionals (degrees of freedom) on $P$ that is unisolvent on $P$, meaning the evaluation map

$$
P \ni v \longmapsto \bigl(\sigma_1(v), \dots, \sigma_m(v)\bigr) \in \mathbb{R}^m
$$

is a linear bijection.

Equivalently, $\dim P = m = |\Sigma|$ and $v \in P$ satisfies $\sigma_i(v) = 0$ for all $i = 1, \dots, m$ only when $v = 0$. The dual basis $\{\phi_1, \dots, \phi_m\} \subset P$ satisfying $\sigma_i(\phi_j) = \delta_{ij}$ is the local nodal basis, and for any function $v$ in the domain of $\Sigma$, the local interpolant is $I_K v = \sum_{i=1}^m \sigma_i(v) \phi_i$.

## Depends on

- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Proof depends on

- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Sources

- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 2, Section 2.3, p. 78.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 3, Definition 3.1.1, p. 69.
