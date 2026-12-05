# Noether gauge identity and covariant current conservation

Gauge invariance of the Yang–Mills action forces the off-shell identity $d_A^*(d_A^* F_A) = 0$ for every smooth connection $A$, which in turn forces covariant conservation $d_A^* J = 0$ of any coupled matter current.

Let $(M, g)$ be an oriented smooth pseudo-Riemannian manifold ($n \ge 2$), $\pi : P \to M$ a smooth principal $G$-bundle, and $\langle \cdot, \cdot \rangle_{\mathfrak{g}}$ a nondegenerate $\operatorname{Ad}$-invariant symmetric bilinear form on $\mathfrak{g}$.

**Theorem (Off-shell Yang–Mills Noether identity).** For every smooth connection $A \in \mathcal{A}(P)$ (whether or not $A$ solves the Yang–Mills equations),

$$
d_A^*(d_A^* F_A) = 0.
$$

Consequently, for any $\operatorname{ad} P$-valued $1$-form current $J \in \Omega^1(M; \operatorname{ad} P)$, a necessary condition for the inhomogeneous Yang–Mills equation $d_A^* F_A = J$ to admit a solution $A$ is covariant current conservation:

$$
d_A^* J = 0.
$$

This identity is both an instance of Noether's second theorem applied to infinitesimal gauge variations $a = d_A \xi$ ($\xi \in \Omega^0_c(M; \operatorname{ad} P)$) and a direct algebraic consequence of $d_A^2(\star F_A) = [F_A \wedge \star F_A] = 0$: for any $\xi \in \Omega^0_c(M; \operatorname{ad} P)$, $\operatorname{Ad}$-invariance and symmetry of the pointwise $2$-form pairing give

$$
\int_M \langle \xi, d_A^*(d_A^* F_A) \rangle_{\mathfrak{g}}\,\mathrm{vol}_g = \int_M \langle d_A \xi, d_A^* F_A \rangle_{\mathfrak{g}, g}\,\mathrm{vol}_g = \left.\frac{d}{dt}\right|_{t=0} \mathcal{YM}(f_t^* A) = 0.
$$

For an Abelian structure group $G = \mathrm{U}(1)$, $d_A^* = d^*$ reduces to ordinary charge conservation $d^* J = 0$; for non-Abelian groups, $J$ carries gauge charge and is covariantly rather than ordinarily conserved.

## Depends on

- [Yang–Mills field equations](yang-mills-field-equations.md)
- [Noether's second theorem and off-shell gauge identities](../variational-mechanics-and-noether-theory/noether-second-theorem-gauge-identities.md)

## Proof depends on

- [Yang–Mills field equations](yang-mills-field-equations.md)
- [Noether's second theorem and off-shell gauge identities](../variational-mechanics-and-noether-theory/noether-second-theorem-gauge-identities.md)
- [Gauge transformations and connection transformation law](gauge-transformation-and-connection-pullback.md)

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 7, §7.3, Theorem 7.3.2 (gauge invariance of the Yang–Mills action and covariant conservation).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapters 4–5 (gauge invariance and covariant conservation of the source current).
- P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts in Mathematics 107, Springer, 1993. https://doi.org/10.1007/978-1-4612-4350-2, Chapter 5, §5.3 (Noether's second theorem applied to gauge theories).
