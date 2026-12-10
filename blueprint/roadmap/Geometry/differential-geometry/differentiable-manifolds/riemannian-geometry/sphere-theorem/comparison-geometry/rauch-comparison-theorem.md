# Rauch comparison theorem

When the sectional curvatures of a Riemannian manifold $M$ are bounded above by those of a comparison manifold $\widetilde{M}$ along corresponding unit-speed geodesics with no interior conjugate points on $\widetilde{M}$, the norms of normal Jacobi fields vanishing at the initial point grow at least as fast in $M$ as in $\widetilde{M}$.

Let $(M, g)$ and $(\widetilde{M}, \tilde g)$ be smooth Riemannian manifolds without boundary with $\dim M \le \dim \widetilde{M}$, and let $\gamma : [0, L] \to M$ and $\tilde\gamma : [0, L] \to \widetilde{M}$ ($L > 0$) be unit-speed geodesics. Let $J$ and $\widetilde{J}$ be Jacobi fields along $\gamma$ and $\tilde\gamma$ such that $J(0) = 0$, $\widetilde{J}(0) = 0$, $\langle D_t J(0), \dot\gamma(0) \rangle = 0$, $\langle D_t \widetilde{J}(0), \dot{\tilde\gamma}(0) \rangle = 0$, and $\|D_t J(0)\| = \|D_t \widetilde{J}(0)\|$.

Assume that $\tilde\gamma$ has no conjugate points to $\tilde\gamma(0)$ in $(0, L)$, and that for every $t \in [0, L]$ and all unit vectors $v \perp \dot\gamma(t)$ and $\tilde v \perp \dot{\tilde\gamma}(t)$,

$$K_M(v, \dot\gamma(t)) \le K_{\widetilde{M}}(\tilde v, \dot{\tilde\gamma}(t)).$$

Then $\gamma$ also has no conjugate points to $\gamma(0)$ in $(0, L)$, and for every $t \in [0, L]$,

$$\|J(t)\|_g \ge \|\widetilde{J}(t)\|_{\tilde g}.$$

Comparing against a space form of constant sectional curvature $\kappa$ bounds $\|d(\exp_p)_v(w)\|$ from below when $K_M \le \kappa$ and from above (with reversed roles) when $K_M \ge \kappa$ before the first conjugate point.

## Depends on

- [Second variation of energy and the index form](second-variation-and-index-form.md)
- [Sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Jacobi fields along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)
- [Conjugate times along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/are-conjugate-along.md)

## Proof depends on

- [Second variation of energy and the index form](second-variation-and-index-form.md)
- [Morse index theorem for geodesics](morse-index-theorem.md)

## Sources

- J. Cheeger and D. G. Ebin, [*Comparison Theorems in Riemannian Geometry*](https://doi.org/10.1090/chel/365), AMS Chelsea, 2008, Ch. 1, §1.10, Theorem 1.28, pp. 29–34.
- M. P. do Carmo, [*Riemannian Geometry*](https://doi.org/10.1007/978-1-4757-2201-7), Birkhäuser, 1992, Ch. 10, Theorem 2.3, pp. 215–218.
