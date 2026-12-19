# Hard Lefschetz theorem for compact Kähler manifolds

On a compact Kähler manifold $(X, \omega)$ of complex dimension $n$, cupping $n - k$ times with the Kähler class $[\omega]$ gives an isomorphism $L^{n-k} : H^k(X, \mathbb{C}) \xrightarrow{\sim} H^{2n-k}(X, \mathbb{C})$ for every $0 \le k \le n$, yielding the Lefschetz primitive decomposition in cohomology.

Let $(X, \omega)$ be a compact connected Kähler manifold of complex dimension $n \ge 0$, and let $L : H^k(X, \mathbb{C}) \to H^{k+2}(X, \mathbb{C})$ denote cup product with the Kähler class $[\omega] \in H^{1,1}(X) \cap H^2(X, \mathbb{R})$. Because $[\Delta_d, L] = [\Delta_d, \Lambda] = 0$, the pointwise $\mathfrak{sl}_2(\mathbb{C})$-triple $(L, \Lambda, H)$ preserves the finite-dimensional harmonic spaces $\mathcal{H}^\bullet(X, \mathbb{C}) \cong H^\bullet(X, \mathbb{C})$. Consequently:

1. **Hard Lefschetz isomorphism.** For every $0 \le k \le n$, the iterated cup product

$$L^{n-k} : H^k(X, \mathbb{C}) \xrightarrow{\;\sim\;} H^{2n-k}(X, \mathbb{C})$$

is an isomorphism of vector spaces mapping $H^{p,q}(X)$ isomorphically onto $H^{p+n-k, q+n-k}(X)$ for all $p + q = k$. When $[\omega] \in H^2(X, \mathbb{Q})$ (in particular, when $X$ is projective and $[\omega] = c_1(\mathcal{O}_X(1))$), $L^{n-k}$ is an isomorphism over $\mathbb{Q}$ and an isomorphism of pure rational Hodge structures $H^k(X, \mathbb{Q}) \xrightarrow{\sim} H^{2n-k}(X, \mathbb{Q})(n-k)$.
2. **Primitive cohomology decomposition.** Define the primitive cohomology in degree $k \le n$ by

$$P^k(X, \mathbb{C}) = \ker\bigl(L^{n-k+1} : H^k(X, \mathbb{C}) \to H^{2n-k+2}(X, \mathbb{C})\bigr) = \ker\bigl(\Lambda : \mathcal{H}^k(X, \mathbb{C}) \to \mathcal{H}^{k-2}(X, \mathbb{C})\bigr).$$

Then $P^k(X, \mathbb{C}) = \bigoplus_{p+q=k} P^{p,q}(X)$ carries a sub-Hodge structure, and for every $0 \le k \le 2n$,

$$H^k(X, \mathbb{C}) = \bigoplus_{r \ge \max(0, k-n)} L^r P^{k-2r}(X, \mathbb{C}).$$

3. **Unimodality of Betti numbers.** For $0 \le k \le n - 2$, $L : H^k(X, \mathbb{C}) \to H^{k+2}(X, \mathbb{C})$ is injective, so $b_k(X) \le b_{k+2}(X)$ and $b_0 \le b_2 \le \cdots$ as well as $b_1 \le b_3 \le \cdots$ up to middle degree $n$.

## Depends on

- [Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms](kahler-lefschetz-operators-and-sl2-action.md)
- [Equality of Laplacians on Kähler manifolds](equality-of-kahler-laplacians.md)
- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Hard Lefschetz for the exterior algebra](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-decomposition-of-exterior-algebras/bij-on-pow-lefschetz-op.md)
- [The Lefschetz decomposition of `⋀ᵏ W`](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-decomposition-of-exterior-algebras/i-sup-map-pow-lefschetz-op.md)
- [Hard Lefschetz](../../../RepresentationTheory/lie-and-topological-representations/representations-of-the-lie-algebra-sl/bij-on-pow.md)

## Proof depends on

- [Equality of Laplacians on Kähler manifolds](equality-of-kahler-laplacians.md)
- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms](kahler-lefschetz-operators-and-sl2-action.md)
- [Hard Lefschetz for the exterior algebra](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-decomposition-of-exterior-algebras/bij-on-pow-lefschetz-op.md)
- [The Lefschetz decomposition of `⋀ᵏ W`](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-decomposition-of-exterior-algebras/i-sup-map-pow-lefschetz-op.md)
- [Hard Lefschetz](../../../RepresentationTheory/lie-and-topological-representations/representations-of-the-lie-algebra-sl/bij-on-pow.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §6.2.3, Theorem 6.25 and Theorem 6.26.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.3, Proposition 3.3.13.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §7, pp. 122–123.
