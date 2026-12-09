# Gromov width of a symplectic manifold

The Gromov width of a $2n$-dimensional symplectic manifold is the supremum of cross-sectional areas $\pi r^2$ of standard symplectic balls that symplectically embed into it, forming the smallest normalized symplectic capacity.

Let $(M, \omega)$ be a nonempty $2n$-dimensional symplectic manifold ($n \ge 1$). The **Gromov width** (or ball capacity) of $(M, \omega)$ is

$$
c_G(M, \omega) = \sup\bigl\{\pi r^2 : r > 0,\; \exists\text{ symplectic embedding } (B^{2n}(r), \omega_0) \hookrightarrow (M, \omega)\bigr\} \in (0, \infty].
$$

1. By Darboux's theorem, $c_G(M, \omega) > 0$ for every nonempty symplectic manifold $(M, \omega)$.

2. $c_G$ is monotone under codimension-$0$ symplectic embeddings, satisfies $c_G(M, \alpha\omega) = |\alpha|\,c_G(M, \omega)$ for all $\alpha \in \mathbb R \setminus \{0\}$, and obeys the volume bound

    $$
    \frac{c_G(M, \omega)^n}{n!} \le \operatorname{Vol}(M, \omega) = \int_M \frac{\omega^n}{n!}.
    $$

3. For every normalized symplectic capacity $c$, monotonicity on embedded balls yields $c_G(M, \omega) \le c(M, \omega)$, so $c_G$ is the minimal normalized symplectic capacity once $c_G(Z^{2n}(1), \omega_0) = \pi$ is established.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Darboux–Weinstein symplectic neighborhood theorem](../linear-and-local-symplectic-geometry/darboux-weinstein-symplectic-neighborhood-theorem.md)
- [Symplectic capacity axioms](symplectic-capacity-axioms.md)

## Proof depends on

- [Darboux–Weinstein symplectic neighborhood theorem](../linear-and-local-symplectic-geometry/darboux-weinstein-symplectic-neighborhood-theorem.md)
- [Symplectic capacity axioms](symplectic-capacity-axioms.md)

## Sources

- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §0.3.A (Symplectic radius / Gromov width).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.1 (Gromov width and minimality among normalized capacities).
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994, [doi:10.1007/978-3-0348-8540-9](https://doi.org/10.1007/978-3-0348-8540-9), §2.1 (Minimal capacity $c_G$).
