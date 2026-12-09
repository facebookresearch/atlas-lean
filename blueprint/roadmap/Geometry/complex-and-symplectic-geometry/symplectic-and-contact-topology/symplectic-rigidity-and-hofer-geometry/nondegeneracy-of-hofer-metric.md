# Nondegeneracy of Hofer's bi-invariant metric

Hofer's distance between two distinct Hamiltonian diffeomorphisms is strictly positive, making $\operatorname{Ham}(M, \omega)$ a genuine bi-invariant metric space on every symplectic manifold.

Let $(M, \omega)$ be a symplectic manifold of dimension $2n$ ($n \ge 1$). For any $\phi, \psi \in \operatorname{Ham}(M, \omega)$,

$$
d_H(\phi, \psi) = 0 \iff \phi = \psi.
$$

Combined with symmetry, the triangle inequality, and symplectic bi-invariance, $(\operatorname{Ham}(M, \omega), d_H)$ is a genuine bi-invariant metric space.

**Proof:** By left-invariance it suffices to show $\|\phi\|_H > 0$ whenever $\phi \neq \operatorname{id}_M$. Pick $p \in M$ with $\phi(p) \neq p$. Because $M$ is Hausdorff and $\phi$ is continuous, there exists an open neighborhood $U$ of $p$ such that $\phi(U) \cap U = \emptyset$. By Darboux's theorem, $U$ contains an embedded symplectic ball $(B^{2n}(r), \omega_0)$ for some $r > 0$, so $c_G(U, \omega) \ge \pi r^2 > 0$. By the Lalonde–McDuff energy–capacity inequality,

$$
\|\phi\|_H \ge e(U; M, \omega) \ge \frac{1}{2}\,c_G(U, \omega) \ge \frac{1}{2}\pi r^2 > 0.
$$

## Depends on

- [Darboux–Weinstein symplectic neighborhood theorem](../linear-and-local-symplectic-geometry/darboux-weinstein-symplectic-neighborhood-theorem.md)
- [Gromov width of a symplectic manifold](gromov-width.md)
- [Hofer's norm and bi-invariant pseudometric on $\operatorname{Ham}(M, \omega)$](hofer-norm-and-hofer-metric.md)
- [Displacement energy and the Lalonde–McDuff energy–capacity inequality](energy-capacity-inequality.md)

## Proof depends on

- [Darboux–Weinstein symplectic neighborhood theorem](../linear-and-local-symplectic-geometry/darboux-weinstein-symplectic-neighborhood-theorem.md)
- [Gromov width of a symplectic manifold](gromov-width.md)
- [Displacement energy and the Lalonde–McDuff energy–capacity inequality](energy-capacity-inequality.md)

## Sources

- F. Lalonde and D. McDuff, *The geometry of symplectic energy*, Ann. of Math. 141 (1995), 349–371, Corollary 1.2, [doi:10.2307/2118524](https://doi.org/10.2307/2118524).
- L. Polterovich, *The Geometry of the Group of Symplectic Diffeomorphisms*, Birkhäuser, 2001, [doi:10.1007/978-3-0348-8299-6](https://doi.org/10.1007/978-3-0348-8299-6), Chapter 1, Theorem 1.3.A (Nondegeneracy of Hofer's metric).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.3 (Nondegeneracy of the Hofer metric).
