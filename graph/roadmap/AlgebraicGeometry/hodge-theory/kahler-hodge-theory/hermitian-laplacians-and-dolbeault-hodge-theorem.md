# Hermitian Laplacians and the Dolbeault Hodge theorem

On a compact Hermitian manifold $(X, h)$, the $\partial$- and $\bar\partial$-Laplacians are formally self-adjoint elliptic operators, yielding finite-dimensional harmonic spaces $\mathcal{H}^{p,q}_{\bar\partial}(X) \cong H^{p,q}_{\bar\partial}(X)$ and Serre duality.

Let $(X, h)$ be a compact connected Hermitian manifold of complex dimension $n \ge 0$ with Riemannian volume form $dV_g = \omega^n / n!$, and extend the pointwise Riemannian inner product to a Hermitian pairing $\langle \alpha, \beta \rangle_h$ on $\mathcal{A}^{p,q}(X)$ (linear in $\alpha$, conjugate-linear in $\beta$) and global $L^2$ inner product $(\alpha, \beta)_{L^2} = \int_X \langle \alpha, \beta \rangle_h\, dV_g$. Define the conjugate-linear Hodge star $\bar\star : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{n-p, n-q}(X)$ by $\bar\star \beta = \star \bar\beta$, so that $\alpha \wedge \bar\star \beta = \langle \alpha, \beta \rangle_h\, dV_g$.

The formal $L^2$-adjoints of $\partial$ and $\bar\partial$ are

$$\partial^* = -\star \bar\partial \star : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{p-1,q}(X), \qquad \bar\partial^* = -\star \partial \star : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{p,q-1}(X),$$

and the associated **complex Laplacians** on $\mathcal{A}^{p,q}(X)$ are

$$\Delta_\partial = \partial\partial^* + \partial^*\partial, \qquad \Delta_{\bar\partial} = \bar\partial\bar\partial^* + \bar\partial^*\bar\partial.$$

Then for every $0 \le p, q \le n$:

1. $\Delta_\partial$ and $\Delta_{\bar\partial}$ are formally self-adjoint elliptic second-order differential operators preserving $\mathcal{A}^{p,q}(X)$.
2. The harmonic space $\mathcal{H}^{p,q}_{\bar\partial}(X) = \ker(\Delta_{\bar\partial}) = \ker(\bar\partial) \cap \ker(\bar\partial^*)$ is finite-dimensional, and $\mathcal{A}^{p,q}(X)$ admits the $L^2$-orthogonal decomposition

$$\mathcal{A}^{p,q}(X) = \mathcal{H}^{p,q}_{\bar\partial}(X) \oplus \bar\partial \mathcal{A}^{p,q-1}(X) \oplus \bar\partial^* \mathcal{A}^{p,q+1}(X).$$

3. Every Dolbeault class contains a unique $\Delta_{\bar\partial}$-harmonic representative, inducing $\mathcal{H}^{p,q}_{\bar\partial}(X) \xrightarrow{\sim} H^{p,q}_{\bar\partial}(X) \cong H^q(X, \Omega^p_X)$.
4. The conjugate-linear star $\bar\star$ maps $\mathcal{H}^{p,q}_{\bar\partial}(X)$ isomorphically onto $\mathcal{H}^{n-p, n-q}_{\bar\partial}(X)$, giving **Serre duality**: the wedge-integration pairing $H^{p,q}_{\bar\partial}(X) \times H^{n-p, n-q}_{\bar\partial}(X) \to \mathbb{C}$, $([\alpha], [\beta]) \mapsto \int_X \alpha \wedge \beta$, is nondegenerate, so $h^{p,q}(X) = h^{n-p, n-q}(X)$.

## Depends on

- [Dolbeault complex and cohomology](dolbeault-complex-and-cohomology.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/riemannian-hodge-star-and-codifferential.md)

## Proof depends on

- [Dolbeault complex and cohomology](dolbeault-complex-and-cohomology.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/riemannian-hodge-star-and-codifferential.md)
- [Harmonic forms are exactly the closed and coclosed forms](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/closed-and-coclosed-forms.md)
- [Finite dimension of the space of harmonic forms](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/finite-dimensional-harmonic-space.md)
- [Smoothness of distributional solutions for the Hodge Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/regularity-of-the-hodge-laplacian.md)
- [Solvability of the Hodge equation on smooth forms](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/solvability-of-the-hodge-laplacian.md)
- [Hodge decomposition theorem](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/hodge-decomposition-theorem.md)

## Sources

- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.2 and §4.1, Corollary 3.2.12 and Proposition 4.1.15.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §5.2–§5.3, Theorem 5.24 and Theorem 5.32.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §6, pp. 100–103.
