# Toponogov's triangle comparison theorem

On a complete Riemannian manifold with sectional curvature $K \ge \kappa$, every admissible minimizing geodesic triangle (perimeter $< 2\pi/\sqrt{\kappa}$ when $\kappa > 0$) and geodesic hinge ($l_2 \le \pi/\sqrt{\kappa}$ when $\kappa > 0$) is at least as fat as its comparison figure in the two-dimensional model space $M_\kappa^2$.

Let $(M, g)$ be a complete, connected smooth Riemannian manifold without boundary of dimension $n \ge 2$ satisfying $K_M \ge \kappa$ for a constant $\kappa \in \mathbb{R}$, and let $M_\kappa^2$ be the simply connected $2$-dimensional space form of constant curvature $\kappa$.

**Triangle version.** Let $\gamma_1, \gamma_2, \gamma_3$ be unit-speed geodesics forming a geodesic triangle in $M$ with lengths $l_1, l_2, l_3 > 0$ such that $\gamma_1, \gamma_3$ are minimizing, $l_2 \le l_1 + l_3$, and (when $\kappa > 0$) $l_1 + l_2 + l_3 < 2\pi/\sqrt{\kappa}$. Then there exists a comparison triangle in $M_\kappa^2$ with side lengths $l_1, l_2, l_3$, and the angles of the triangle in $M$ at the vertices adjacent to $\gamma_2$ are at least the corresponding angles in $M_\kappa^2$.

**Hinge version.** For any geodesic hinge $(\gamma_1, \gamma_2, \alpha)$ in $M$ with $\gamma_1 : [0, l_1] \to M$ minimizing, $\gamma_2 : [0, l_2] \to M$ a geodesic with $l_2 \le \pi/\sqrt{\kappa}$ when $\kappa > 0$, meeting at angle $\alpha \in [0, \pi]$, and a comparison hinge $(\tilde\gamma_1, \tilde\gamma_2, \alpha)$ in $M_\kappa^2$ with equal lengths and angle,

$$d_M(\gamma_1(l_1), \gamma_2(l_2)) \le d_{M_\kappa^2}(\tilde\gamma_1(l_1), \tilde\gamma_2(l_2)).$$

## Depends on

- [Sectional curvature bounded below](../../curvature-of-riemannian-manifolds/sectional-curvature-ge.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Rauch comparison theorem](rauch-comparison-theorem.md)

## Proof depends on

- [Rauch comparison theorem](rauch-comparison-theorem.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Jacobi fields along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)
- [Conjugate times along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/are-conjugate-along.md)

## Sources

- J. Cheeger and D. G. Ebin, [*Comparison Theorems in Riemannian Geometry*](https://doi.org/10.1090/chel/365), AMS Chelsea, 2008, Ch. 2, Theorem 2.2, pp. 42–51.
- P. Petersen, [*Riemannian Geometry*](https://doi.org/10.1007/978-3-319-26654-1), 3rd ed., Springer GTM 171, 2016, Ch. 12, §12.2, Theorem 12.2.2.
