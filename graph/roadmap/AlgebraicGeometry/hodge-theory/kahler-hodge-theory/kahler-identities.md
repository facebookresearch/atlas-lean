# Kähler identities

On any Kähler manifold $(X, \omega)$, the commutators of the Lefschetz operators $L$ and $\Lambda$ with $\partial$, $\bar\partial$, $\partial^*$, and $\bar\partial^*$ satisfy the four Kähler identities, notably $[\Lambda, \bar\partial] = -i\partial^*$ and $[\Lambda, \partial] = i\bar\partial^*$.

Let $(X, h)$ be a Kähler manifold of complex dimension $n \ge 0$ with Kähler form $\omega = -\operatorname{Im}(h) = \frac{i}{2}\sum_{j,k} h_{j\bar k}\, dz_j \wedge d\bar z_k$, Lefschetz operator $L(\alpha) = \omega \wedge \alpha$, and pointwise adjoint $\Lambda = L^*$. Then on $\mathcal{A}^\bullet(X)$, the following four commutator identities hold:

$$[\Lambda, \bar\partial] = -i\partial^*, \qquad [\Lambda, \partial] = i\bar\partial^*,$$

$$[L, \bar\partial^*] = -i\partial, \qquad [L, \partial^*] = i\bar\partial.$$

Equivalently, setting $d = \partial + \bar\partial$ and $d^c = i(\bar\partial - \partial)$ (with formal adjoints $d^* = \partial^* + \bar\partial^*$ and $(d^c)^* = i(\partial^* - \bar\partial^*)$),

$$[\Lambda, d] = -(d^c)^*, \qquad [L, d^*] = d^c, \qquad [L, d] = 0, \qquad [\Lambda, d^*] = 0.$$

The identities are proved first for the standard flat Kähler metric on $\mathbb{C}^n$ by direct calculation on coordinate forms, and then transferred to an arbitrary Kähler manifold by observing that each identity involves at most first derivatives of the metric $h_{j\bar k}$, which vanish at any given point $x \in X$ in holomorphic geodesic coordinates.

## Depends on

- [Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms](kahler-lefschetz-operators-and-sl2-action.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](hermitian-laplacians-and-dolbeault-hodge-theorem.md)

## Proof depends on

- [Hermitian and Kähler manifolds](hermitian-and-kahler-manifolds.md)
- [Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms](kahler-lefschetz-operators-and-sl2-action.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](hermitian-laplacians-and-dolbeault-hodge-theorem.md)

## Sources

- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.1, Proposition 3.1.12 and Corollary 3.1.13.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §6.1.2, Proposition 6.5.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §7, pp. 111–115.
