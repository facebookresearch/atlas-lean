# Otal–Croke global marked-length-spectrum rigidity for negatively curved surfaces

Any two smooth Riemannian metrics $g_1, g_2$ of strictly negative Gaussian curvature on a closed connected surface $M$ of dimension $2$ having the same marked length spectrum $\mathcal{L}_{g_1} = \mathcal{L}_{g_2}$ are globally isometric by a diffeomorphism isotopic to the identity, settling the Burns–Katok conjecture in dimension $2$.

Let $M$ be a closed connected smooth surface ($\dim M = 2$), and let $g_1, g_2$ be two smooth Riemannian metrics on $M$ with strictly negative Gaussian curvature everywhere ($K_{g_1} < 0$ and $K_{g_2} < 0$).

**Theorem (Otal, Croke).** If $g_1$ and $g_2$ have the same marked length spectrum,

$$
\mathcal{L}_{g_1}(c) = \mathcal{L}_{g_2}(c) \qquad \text{for every nontrivial free homotopy class } c \in \mathcal{C},
$$

then there exists a smooth diffeomorphism $\psi : M \to M$ isotopic to the identity such that $\psi^* g_2 = g_1$. (Croke's theorem extends to nonpositively curved surfaces as well.)

## Expansion

A complete expansion of the global two-dimensional marked-length-spectrum rigidity proof should break down into:

- **Liouville geodesic currents and intersection numbers (Otal 1990):** identify the Liouville measure on the space of geodesics of the universal cover $\widetilde{M}$ with a $\pi_1(M)$-invariant geodesic current, and prove that $\mathcal{L}_{g_1} = \mathcal{L}_{g_2}$ forces the two Liouville currents to have identical intersection numbers with all closed geodesics, hence to coincide identically on $(\partial_\infty \widetilde{M})^2 \setminus \Delta$.
- **Equality of cross-ratios and angle-preserving conjugacy:** deduce from equality of Liouville currents that the canonical boundary-induced homeomorphism of geodesic spaces preserves angles between intersecting geodesics (or, in Croke's approach, saturate the Santaló–Cauchy–Schwarz inequality for the flip-invariant conjugacy between $S_{g_1} M$ and $S_{g_2} M$).
- **Projection to a smooth global isometry:** prove that the angle-preserving conjugacy between $S_{g_1} M$ and $S_{g_2} M$ commutes with the base projections and descends to a smooth isometry $\psi : (M, g_1) \to (M, g_2)$ isotopic to the identity.

## Depends on

- [Marked length spectrum and the Burns–Katok rigidity conjecture](marked-length-spectrum-and-burns-katok-conjecture.md)
- [Geodesic flows on negatively curved manifolds are contact Anosov](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)

## Proof depends on

- [Marked length spectrum and the Burns–Katok rigidity conjecture](marked-length-spectrum-and-burns-katok-conjecture.md)
- [Geodesic flows on negatively curved manifolds are contact Anosov](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)
- [Santaló's integral formula on unit tangent bundles](santalo-formula.md)

## Sources

- J.-P. Otal, *Le spectre marqué des longueurs des surfaces à courbure négative*, Ann. of Math. (2) 131 (1990), no. 1, 151–162, [DOI: 10.2307/1971511](https://doi.org/10.2307/1971511).
- C. B. Croke, *Rigidity for surfaces of non-positive curvature*, Comment. Math. Helv. 65 (1990), no. 1, 150–169, [DOI: 10.1007/BF02566599](https://doi.org/10.1007/BF02566599).
