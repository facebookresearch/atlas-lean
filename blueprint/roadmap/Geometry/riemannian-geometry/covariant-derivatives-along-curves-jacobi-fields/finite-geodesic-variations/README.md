# Jacobi fields from geodesic variations

On a smooth finite-dimensional Riemannian manifold without boundary, vary an affinely parametrised geodesic smoothly through geodesics on a common interval $[a,b]$, $a<b$, smoothly up to the endpoints. The variation field $J$ on the central curve satisfies $D_t^2J=R(\dot\gamma,J)\dot\gamma$ for the convention $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$. If the initial point is fixed and the initial velocity varies as $v+sw$, the field starts at zero with covariant derivative $w$.

## Idea

The time velocity is parallel on every geodesic in the family. To differentiate that fact in the variation parameter, one swaps the order of two covariant derivatives. The order matters: their difference is exactly the curvature term. Neither the calculation nor its initial conditions ask what happens after the geodesic segment ends.

## Statements

- [The Jacobi equation and its fixed-base initial data](variation-field.md)
- [Curvature in a two-parameter family](curvature-commutator.md) — the commutation step, valid for arbitrary smooth fields along the family.

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §4.4.3, Lemma 4.54, p. 201.
- [Tau Ceti Riemannian geometry roadmap, §2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1495-L1516).
