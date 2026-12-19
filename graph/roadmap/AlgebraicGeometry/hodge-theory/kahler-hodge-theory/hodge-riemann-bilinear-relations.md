# Hodge–Riemann bilinear relations

On a compact Kähler manifold $(X, \omega)$ of complex dimension $n$, the intersection pairing $Q_k(\alpha, \beta) = (-1)^{k(k-1)/2} \int_X \alpha \wedge \beta \wedge \omega^{n-k}$ on primitive cohomology $P^k(X)$ satisfies Hodge-type orthogonality and alternating-sign positivity $i^{p-q} Q_k(\alpha, \bar\alpha) > 0$ on $P^{p,q}(X) \setminus \{0\}$.

Let $(X, \omega)$ be a compact connected Kähler manifold of complex dimension $n \ge 0$, and fix $0 \le k \le n$. Define the $(-1)^k$-symmetric bilinear form $Q_k : H^k(X, \mathbb{C}) \times H^k(X, \mathbb{C}) \to \mathbb{C}$ by

$$Q_k(\alpha, \beta) = (-1)^{k(k-1)/2} \int_X \alpha \wedge \beta \wedge \omega^{n-k}.$$

When restricted to the primitive cohomology $P^k(X, \mathbb{C}) = \bigoplus_{p+q=k} P^{p,q}(X)$, $Q_k$ satisfies the two **Hodge–Riemann bilinear relations**:

1. **First relation (orthogonality).** $Q_k(P^{p,q}(X), P^{p',q'}(X)) = 0$ whenever $(p', q') \ne (q, p)$.
2. **Second relation (positivity).** For every nonzero primitive $(p,q)$-class $\alpha \in P^{p,q}(X) \setminus \{0\}$ with $p + q = k$,

$$i^{p-q} Q_k(\alpha, \bar\alpha) = (-1)^{k(k-1)/2} i^{p-q} \int_X \alpha \wedge \bar\alpha \wedge \omega^{n-k} > 0.$$

Equivalently, introducing the Weil operator $C$ acting on $H^{p,q}(X)$ as multiplication by $i^{p-q}$, the Hermitian form $h_k(\alpha, \beta) = Q_k(C\alpha, \bar\beta)$ is positive definite on $P^k(X, \mathbb{C})$, and the Lefschetz decomposition $H^k(X, \mathbb{C}) = \bigoplus_r L^r P^{k-2r}(X, \mathbb{C})$ is orthogonal for $Q_k$.

As an immediate corollary for $n = 2$ (**Hodge index theorem**), the intersection form on $H^{1,1}_{\mathbb{R}}(X)$ has signature $(1, h^{1,1}(X) - 1)$: positive on $\mathbb{R} \cdot [\omega]$ and negative definite on the primitive subspace $P^{1,1}_{\mathbb{R}}(X) = [\omega]^\perp \cap H^{1,1}_{\mathbb{R}}(X)$. More generally, for any compact Kähler manifold of even complex dimension $2m$, the signature $\tau(X)$ of the intersection form on $H^{2m}(X, \mathbb{R})$ equals $\sum_{p,q} (-1)^q h^{p,q}(X)$.

## Depends on

- [Hard Lefschetz theorem for compact Kähler manifolds](hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Poincaré duality in de Rham cohomology](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-poincare-duality.md)

## Proof depends on

- [Hard Lefschetz theorem for compact Kähler manifolds](hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms](kahler-lefschetz-operators-and-sl2-action.md)
- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Poincaré duality in de Rham cohomology](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-poincare-duality.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §6.3.2, Theorem 6.32 and Theorem 6.33.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.3, Proposition 3.3.15 and Corollary 3.3.17.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §7, pp. 123–126.
