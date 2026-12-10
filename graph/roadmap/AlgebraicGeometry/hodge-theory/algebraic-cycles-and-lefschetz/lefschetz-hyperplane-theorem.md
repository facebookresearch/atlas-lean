# Lefschetz hyperplane theorem

For a smooth ample divisor $Y$ on an $n$-dimensional smooth complex projective variety $X$, the restriction map $i^* : H^k(X, \mathbb{Z}) \to H^k(Y, \mathbb{Z})$ is an isomorphism for $k < n - 1$ and injective with torsion-free cokernel for $k = n - 1$, respecting Hodge structures.

Let $X$ be a smooth connected complex projective variety of complex dimension $n \ge 1$, and let $i : Y \hookrightarrow X$ be a smooth hypersurface that is the zero locus of a holomorphic section of an ample line bundle on $X$ (in particular, a smooth hyperplane section $Y = X \cap H$ of an embedding $X \hookrightarrow \mathbb{CP}^N$). Then:

1. **Andreotti–Frankel CW bound and Poincaré–Lefschetz duality.** The complement $U = X \setminus Y$ is a smooth affine complex variety of complex dimension $n$. By Morse theory for the squared Euclidean distance function on a closed embedding $U \hookrightarrow \mathbb{C}^M$ (Andreotti–Frankel), every critical point has Morse index at most $n$, so $U$ has the homotopy type of a CW complex of real dimension at most $n$. Hence $H_j(U; \mathbb{Z}) = 0$ for all $j > n$ and $H_n(U; \mathbb{Z})$ is torsion-free; by Poincaré–Lefschetz duality $H^k(X, Y; \mathbb{Z}) \cong H_{2n-k}(U; \mathbb{Z})$, one obtains $H^k(X, Y; \mathbb{Z}) = 0$ for $k < n$ and $H^n(X, Y; \mathbb{Z})$ torsion-free, and dually $H_k(X, Y; \mathbb{Z}) = 0$ for $k < n$ (with $\pi_k(X, Y) = 0$ for $k < n$).
2. **Cohomology and Gysin maps.** From the long exact sequence of the pair $(X, Y)$, the pullback

$$i^* : H^k(X, \mathbb{Z}) \longrightarrow H^k(Y, \mathbb{Z})$$

is an isomorphism for all $k < n - 1$, and is injective with torsion-free cokernel for $k = n - 1$. Dually, the Gysin pushforward $i_* : H^k(Y, \mathbb{Z}) \to H^{k+2}(X, \mathbb{Z})$ is an isomorphism for $k > n - 1$ and surjective for $k = n - 1$.
3. **Compatibility with Hodge structures.** For every $k < n - 1$, $i^*$ is an isomorphism of pure integral Hodge structures; for $k = n - 1$, $i^*$ embeds $H^{n-1}(X, \mathbb{Q})$ as a sub-Hodge structure of $H^{n-1}(Y, \mathbb{Q})$ admitting the orthogonal decomposition of pure rational Hodge structures

$$H^{n-1}(Y, \mathbb{Q}) = i^* H^{n-1}(X, \mathbb{Q}) \oplus \ker\bigl(i_* : H^{n-1}(Y, \mathbb{Q}) \to H^{n+1}(X, \mathbb{Q})\bigr)$$

with respect to the intersection pairing on $H^{n-1}(Y, \mathbb{Q})$ (where $\ker(i_*)$ is the space of vanishing cohomology).

## Depends on

- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ [M] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](../../../Topology/algebraic-topology/orientation-duality/poincare-duality-theorem.md)
- [Poincaré–Lefschetz duality](../../../Topology/algebraic-topology/orientation-duality/poincare-lefschetz-duality.md)
- [Fundamental class of a closed R-oriented manifold](../../../Topology/algebraic-topology/orientation-duality/fundamental-class.md)

## Proof depends on

- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ [M] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](../../../Topology/algebraic-topology/orientation-duality/poincare-duality-theorem.md)
- [Poincaré–Lefschetz duality](../../../Topology/algebraic-topology/orientation-duality/poincare-lefschetz-duality.md)
- [Fundamental class of a closed R-oriented manifold](../../../Topology/algebraic-topology/orientation-duality/fundamental-class.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §1.2, Theorem 1.23, Corollary 1.24, and Lemma 2.27.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 1, §2, pp. 156–162.
- A. Andreotti and T. Frankel, *The Lefschetz theorem on hyperplane sections*, [Ann. of Math. 69 (1959), 713–717](https://doi.org/10.2307/1970034), Theorem.
