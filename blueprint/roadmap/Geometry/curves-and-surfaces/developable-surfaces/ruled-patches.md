# Straight segments and a test for flatness

A local ruling is a family of straight segments, not necessarily complete lines. Write a smooth regular ruled patch in Euclidean three-space as $X(t,r)=c(t)+r d(t)$, with $d$ a unit vector. Here $N$ is a choice of unit normal, $S=-dN$ denotes the negative differential of the normal, and $K=\det S$. Developability means that the induced metric is locally isometric to the Euclidean plane; this condition is stronger than being ruled.

## Expansion

- Put $g_{ij}=\langle X_i,X_j\rangle$ and $b_{ij}=\langle X_{ij},N\rangle$ for $i,j\in\{t,r\}$. Since $X_{rr}=0$, the ruling direction has zero normal curvature and $K=-\langle d',N\rangle^2/\det g\le 0$. Thus $K=0$ exactly where $c',d,d'$ are coplanar.
- Along an entire regular ruling segment the tangent plane is constant if $c',d,d'$ are coplanar at its parameter $t$: its direction space is spanned by $d$ and $c'+r d'$. Conversely constancy forces $d'$ into that plane. When the test holds throughout the patch it is intrinsically locally Euclidean.
- For a smooth regular curve in a plane, translating it in a fixed direction transverse to the plane gives a cylinder with constant tangent plane along each generator. Joining the curve to a fixed point outside the plane gives the same constancy on the regular cone away from its vertex, even though its generators are not parallel.
- For the tangent surface $X(t,r)=c(t)+r c'(t)$ of a smooth curve with $c',c''$ independent, the tangent plane has directions $c',c''$ for $r\ne0$. At $r=0$ this parametrisation loses rank. Neither the singular edge nor a cone vertex is covered by the regular-patch test.
- The hyperboloid $x^2+y^2-z^2=1$ has straight lines in two directions through every point, but is not developable. The parametrisations $(\cos t,\sin t,0)+r(\mp\sin t,\pm\cos t,1)$ exhibit the two families; the three vectors in the coplanarity test are independent for either family.

## Depends on

- [Euclidean three-space and its inner product](../f-ry-milnor-theorem/space.md)
- [Second fundamental form on a regular level](../curvature-of-hypersurfaces/level-set-second-fundamental-form.md) (on tangent vectors its gradient-normal convention represents $+dN$; the sign reversal does not change a two-dimensional determinant)
- [Metric in local coordinates](../../riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [Sectional curvature](../../riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §4.5, Theorem 4.57(i), Exercise 4.65(i)–(iii) and Remark 4.66, pp. 203, 205–206 (local flatness and examples; only regular portions are used).
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=319), 2026–27, §3.6.6, Proposition 3.54, formula (150) and the ruled-surface example, p. 319. The test is the determinant formula applied to a parametrisation affine in one variable.
