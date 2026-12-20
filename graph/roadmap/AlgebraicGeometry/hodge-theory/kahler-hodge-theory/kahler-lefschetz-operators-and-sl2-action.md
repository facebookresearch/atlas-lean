# Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms

On a Hermitian manifold $(X, \omega)$ of complex dimension $n$, exterior multiplication $L(\alpha) = \omega \wedge \alpha$, its pointwise adjoint $\Lambda = L^*$, and the degree operator $H$ satisfy the $\mathfrak{sl}_2(\mathbb{C})$ commutation relations and the pointwise Weil star identity on $\mathcal{A}^\bullet(X)$.

Let $(X, h)$ be a Hermitian manifold of complex dimension $n \ge 0$ with fundamental $(1,1)$-form $\omega \in \mathcal{A}^{1,1}_{\mathbb{R}}(X)$ and pointwise Hodge star $\star$. Define three $C^\infty(X)$-linear operators on $\mathcal{A}^\bullet(X) = \bigoplus_{k=0}^{2n} \mathcal{A}^k(X)$:

- The **Lefschetz operator** $L : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{p+1, q+1}(X)$ given by $L(\alpha) = \omega \wedge \alpha$.
- The **dual Lefschetz operator** $\Lambda = L^* : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{p-1, q-1}(X)$, the pointwise Hermitian adjoint of $L$, equivalently $\Lambda = \star^{-1} L \star$ (with $\Lambda = 0$ on degrees $0$ and $1$).
- The **weight (degree) operator** $H : \mathcal{A}^\bullet(X) \to \mathcal{A}^\bullet(X)$ acting on $\mathcal{A}^k(X)$ as multiplication by $k - n$.

These real operators satisfy the $\mathfrak{sl}_2(\mathbb{C})$-commutation relations pointwise on $\mathcal{A}^\bullet(X)$:

$$[L, \Lambda] = H, \qquad [H, L] = 2L, \qquad [H, \Lambda] = -2\Lambda.$$

A form $\alpha \in \mathcal{A}^k(X)$ ($0 \le k \le n$) is **primitive** if $\Lambda \alpha = 0$ (equivalently, $L^{n-k+1} \alpha = 0$). Pointwise $\mathfrak{sl}_2$-representation theory yields the Lefschetz decomposition $\mathcal{A}^k(X) = \bigoplus_{r \ge \max(0, k-n)} L^r P^{k-2r}(X)$ and the pointwise Weil identity on primitive $(p,q)$-forms ($p+q = k \le n$):

$$\star \alpha = (-1)^{k(k+1)/2} i^{p-q} \frac{L^{n-k} \alpha}{(n-k)!}.$$

## Depends on

- [Hermitian and Kähler manifolds](hermitian-and-kahler-manifolds.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/riemannian-hodge-star-and-codifferential.md)
- [Lefschetz Op](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-operators-on-exterior-algebras/lefschetz-op.md)
- [Dual Lefschetz Op](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-operators-on-exterior-algebras/dual-lefschetz-op.md)
- [The commutation relation `(L, Λ) = H`](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-operators-on-exterior-algebras/lefschetz-op-dual-lefschetz-op-sub.md)

## Proof depends on

- [Hermitian and Kähler manifolds](hermitian-and-kahler-manifolds.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/riemannian-hodge-star-and-codifferential.md)
- [Lefschetz Op](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-operators-on-exterior-algebras/lefschetz-op.md)
- [Dual Lefschetz Op](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-operators-on-exterior-algebras/dual-lefschetz-op.md)
- [The commutation relation `(L, Λ) = H`](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-operators-on-exterior-algebras/lefschetz-op-dual-lefschetz-op-sub.md)
- [The Lefschetz decomposition of `⋀ᵏ W`](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/lefschetz-operators-and-mixed-weight-filtrations/lefschetz-decomposition-of-exterior-algebras/i-sup-map-pow-lefschetz-op.md)
- [Hodge Star spec](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/hodge-star-and-wedge-pairings/hodge-star-operator/hodge-star-spec.md)

## Sources

- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §1.2, Proposition 1.2.26, Proposition 1.2.30, and Proposition 1.2.31.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §6.2.1, Proposition 6.22 and Proposition 6.29.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §7, pp. 111–123.
