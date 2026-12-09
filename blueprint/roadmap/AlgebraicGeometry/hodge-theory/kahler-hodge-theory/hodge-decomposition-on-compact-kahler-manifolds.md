# Hodge decomposition on compact Kähler manifolds

For any compact Kähler manifold $X$, complex cohomology decomposes canonically as $H^k(X, \mathbb{C}) = \bigoplus_{p+q=k} H^{p,q}(X)$ with $H^{q,p}(X) = \overline{H^{p,q}(X)}$ and $H^{p,q}(X) \cong H^q(X, \Omega^p_X)$, defining a pure Hodge structure of weight $k$ and forcing all odd Betti numbers to be even.

Let $X$ be a compact connected Kähler manifold of complex dimension $n \ge 0$, and fix $0 \le k \le 2n$. Let $\mathcal{H}^k(X, \mathbb{C})$ denote the space of $\Delta_d$-harmonic complex $k$-forms and $\mathcal{H}^{p,q}(X) = \mathcal{H}^k(X, \mathbb{C}) \cap \mathcal{A}^{p,q}(X)$. Then:

1. Because $\Delta_d = 2\Delta_{\bar\partial}$ preserves bidegree, $\mathcal{H}^k(X, \mathbb{C}) = \bigoplus_{p+q=k} \mathcal{H}^{p,q}(X)$, and transport via the de Rham and Hodge isomorphisms produces a canonical direct sum decomposition

$$H^k(X, \mathbb{C}) = \bigoplus_{p+q=k} H^{p,q}(X), \qquad H^{p,q}(X) \cong \mathcal{H}^{p,q}(X) \cong H^{p,q}_{\bar\partial}(X) \cong H^q(X, \Omega^p_X),$$

where $H^{p,q}(X)$ consists of the de Rham classes representable by closed $(p,q)$-forms.
2. **Independence of the Kähler metric.** The decreasing **Hodge filtration** $F^p H^k(X, \mathbb{C}) = \bigoplus_{r \ge p} H^{r, k-r}(X)$ is intrinsic to the complex structure on $X$, and $H^{p,q}(X) = F^p H^k(X, \mathbb{C}) \cap \overline{F^q H^k(X, \mathbb{C})}$ is independent of the choice of Kähler metric.
3. **Hodge symmetry and parity of Betti numbers.** Complex conjugation satisfies $\overline{H^{p,q}(X)} = H^{q,p}(X)$, so the Hodge numbers $h^{p,q}(X) = \dim_{\mathbb{C}} H^{p,q}(X)$ satisfy $h^{p,q}(X) = h^{q,p}(X)$ and $b_k(X) = \sum_{p+q=k} h^{p,q}(X)$. In particular, for every odd $k = 2m+1$,

$$b_{2m+1}(X) = 2 \sum_{p=0}^m h^{p, 2m+1-p}(X) \in 2\mathbb{Z}.$$

4. **Functoriality.** Every holomorphic map $f : X \to Y$ between compact Kähler manifolds induces a morphism of pure Hodge structures $f^* : H^k(Y, \mathbb{Z}) \to H^k(X, \mathbb{Z})$ of weight $k$.

## Depends on

- [Equality of Laplacians on Kähler manifolds](equality-of-kahler-laplacians.md)
- [Hodge isomorphism theorem](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/hodge-isomorphism-theorem.md)
- [De Rham's theorem](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-theorem.md)
- [Pure Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/pure-hodge-structure.md)

## Proof depends on

- [Equality of Laplacians on Kähler manifolds](equality-of-kahler-laplacians.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](hermitian-laplacians-and-dolbeault-hodge-theorem.md)
- [Hodge isomorphism theorem](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/hodge-isomorphism-theorem.md)
- [De Rham's theorem](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-theorem.md)
- [Pure Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/pure-hodge-structure.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §6.1.3, Theorem 6.11 and Corollary 6.12.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.2, Corollary 3.2.12 and Proposition 3.2.13.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §7, pp. 116–118.
