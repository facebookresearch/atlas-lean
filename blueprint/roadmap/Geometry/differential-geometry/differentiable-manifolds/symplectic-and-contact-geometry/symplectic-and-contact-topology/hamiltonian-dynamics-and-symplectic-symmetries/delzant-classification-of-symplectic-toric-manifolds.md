# Delzant's classification of symplectic toric manifolds

Equivariant symplectomorphism classes of compact connected $2n$-dimensional symplectic toric manifolds correspond bijectively to Delzant polytopes in $(\mathbb R^n)^*$ up to translation.

Let $n \ge 1$. Two $2n$-dimensional symplectic toric manifolds $(M_1, \omega_1, T^n, \mu_1)$ and $(M_2, \omega_2, T^n, \mu_2)$ are **equivariantly symplectomorphic** if there exists a $T^n$-equivariant symplectomorphism $\varphi : (M_1, \omega_1) \to (M_2, \omega_2)$ (which automatically shifts $\mu_1$ and $\mu_2$ by a constant vector in $(\mathbb R^n)^*$).

1. For every symplectic toric manifold $(M, \omega, T^n, \mu)$, the moment image $\Delta = \mu(M) \subset (\mathbb R^n)^*$ is a Delzant polytope.

2. **Existence (Delzant construction):** Write a Delzant polytope in terms of its $d$ primitive outward facet normals $u_1, \dots, u_d \in \mathbb Z^n$ and constants $c = (c_1, \dots, c_d) \in \mathbb R^d$ as

    $$
    \Delta = \bigl\{x \in (\mathbb R^n)^* : \langle x, u_i \rangle \le c_i,\; i = 1, \dots, d\bigr\}.
    $$

    The surjective linear map $\beta : \mathbb R^d \to \mathbb R^n$ sending $e_i \mapsto u_i$ has a $(d-n)$-dimensional kernel $\mathfrak n = \ker \beta$ (inclusion $\iota : \mathfrak n \hookrightarrow \mathbb R^d$) integrating to a subtorus $N \subset T^d = \mathbb R^d / (2\pi \mathbb Z)^d$. Under the standard $T^d$-action on $(\mathbb C^d, \omega_0 = \sum_{j=1}^d dx_j \wedge dy_j)$ with moment map $\mu_{T^d}(z) = -\frac{1}{2}(|z_1|^2, \dots, |z_d|^2)$ (for $\iota_{X_\xi}\omega_0 = d\langle \mu, \xi \rangle$), the induced moment map $\mu_N = \iota^* \circ \mu_{T^d} : \mathbb C^d \to \mathfrak n^*$ has $\iota^*(-c)$ as a regular value on which $N$ acts freely. Marsden–Weinstein–Meyer reduction $M_\Delta = \mu_N^{-1}(\iota^*(-c)) / N$ produces a symplectic toric manifold with residual $T^d / N \cong T^n$ moment polytope $\Delta$.

3. **Uniqueness:** The assignment $[(M, \omega, T^n, \mu)] \mapsto [\mu(M)]$ is a bijection onto equivalence classes of Delzant polytopes modulo translation in $(\mathbb R^n)^*$.

## Depends on

- [Marsden–Weinstein–Meyer symplectic reduction theorem](marsden-weinstein-meyer-symplectic-reduction.md)
- [Atiyah–Guillemin–Sternberg convexity theorem](atiyah-guillemin-sternberg-convexity-theorem.md)
- [Symplectic toric manifolds and Delzant polytopes](delzant-polytope-and-symplectic-toric-manifold.md)

## Proof depends on

- [Marsden–Weinstein–Meyer symplectic reduction theorem](marsden-weinstein-meyer-symplectic-reduction.md)
- [Atiyah–Guillemin–Sternberg convexity theorem](atiyah-guillemin-sternberg-convexity-theorem.md)
- [Symplectic toric manifolds and Delzant polytopes](delzant-polytope-and-symplectic-toric-manifold.md)

## Sources

- T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc. Math. France 116 (1988), 315–339, Théorème 2.1, [doi:10.24033/bsmf.2100](https://doi.org/10.24033/bsmf.2100).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), Theorem 28.2 and Chapter 29 (Delzant's theorem and construction).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.5 (Delzant's classification theorem).
