# Shortest geodesics in a free homotopy class

Fix a connected finite-dimensional smooth Riemannian manifold without boundary. Measure length with its intrinsic distance. For an oriented free homotopy class $C$ of continuous loops, let $\ell(C)$ be the infimum of the lengths of its piecewise smooth loops. A homotopy may move the base point; it does not identify a loop with its reverse by convention. A shortest loop in a nontrivial class determines a periodic trajectory in the unit tangent bundle, returning with its velocity, not just to its base point.

## Expansion

- Establish free homotopy under sufficiently small uniform perturbations of a loop with image in a fixed compact set. Replacement by short geodesic polygons gives the same length infimum for rectifiable and piecewise smooth representatives.
- On a complete manifold, prove that the infimum is attained precisely when some minimising sequence meets a single compact set at every term. Show smooth closure of a constant-speed minimiser, including at the parameter seam. In particular, on a compact manifold a nontrivial class gives a unit-speed orbit of period $\ell(C)$.
- For a deck transformation $g$ representing the oriented conjugacy class, express $\ell(C)$ as the infimum of $d(x,gx)$ over the entire universal Riemannian cover. On a complete manifold the loop infimum is attained exactly when the displacement takes its minimum.
- For the cylinder with metric $dr^2+(1+e^{-r})^2d\theta^2$ and angle modulo $2\pi$, compute the infimum $2\pi |k|$ in each nonzero winding class. Show that it is not attained despite global injectivity radius $\pi$, and that there is no nonconstant periodic geodesic.

## Depends on

- [Geodesic flow on the unit tangent bundle](is-unit-geodesic-flow.md)
- [Closed geodesic](../../metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md)
- [Injectivity radius](../riemannian-exponential-map-injectivity-radius-an/injectivity-radius.md)

## Proof depends on

- [Hopf–Rinow completeness equivalence](../hopf-rinow-theorem/hopf-rinow.md); the properness and shortest-segment forms of the classical theorem.
- Convex normal neighbourhoods, arclength parametrisation, compact-target Arzelà–Ascoli, lower semicontinuity of metric length, and path lifting in the universal cover.

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=278), 2026–27, Corollary 3.20, pp. 278–279.
- M. Ludewig, [*More differential geometry*](https://matthias-ludewig.eu/NotesAddendum.pdf#page=7), §5.7, Theorem 5.15 and Lemma 5.16, pp. 7–9.
- B. de Smit, R. Gornet and C. J. Sutton, [*Sunada’s method and the covering spectrum*](https://arxiv.org/pdf/0905.0380v2#page=5), Example 2.4, p. 5.
- C. Sormani and G. Wei, [*Various covering spectra for complete metric spaces*](https://web.math.ucsb.edu/~wei/paper/Sormani-Wei2015.pdf#page=6), Example 2.3, p. 176, for comparison: their warping function is $1+e^{-r^2}$, not the monotone function above.
