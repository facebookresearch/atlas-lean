# Lambert cylindrical equal-area: when map cells measure land area

On a sphere, the equatorial Lambert cylindrical equal-area map sends a latitude–longitude cell inside one chart to a rectangle with the same surface area.

Let $R>0$, with all angles in radians. Choose one longitude chart $(c,c+2\pi)$, a central meridian $\lambda_0\in\mathbb R$, and bounds

$$
-\pi/2<\phi_1<\phi_2<\pi/2,\qquad
c<\lambda_1<\lambda_2<c+2\pi,\qquad
\Delta\lambda=\lambda_2-\lambda_1.
$$

On the sphere parametrized by $P(\phi,\lambda)=R(\cos\phi\cos\lambda,\cos\phi\sin\lambda,\sin\phi)$, define

$$
x=R(\lambda-\lambda_0),\qquad y=R\sin\phi,
$$

with $\lambda$ the longitude in the chart and $\lambda-\lambda_0$ not reduced.

For a smooth one-to-one regular patch $r:D\to\mathbb R^3$, surface area means the standard parametric area

$$
\operatorname{area}(r(D))=\iint_D\|r_u\times r_v\|\,du\,dv.
$$

The patch below has continuous partial derivatives and nonvanishing cross product on its compact parameter rectangle, so this definition applies and the integral is finite. This is surface area, not the volume Jacobian in three-dimensional spherical coordinates.

**Theorem.** The patch $S=P([\phi_1,\phi_2]\times[\lambda_1,\lambda_2])$ maps bijectively onto

$$
Q=[R(\lambda_1-\lambda_0),R(\lambda_2-\lambda_0)]
\times[R\sin\phi_1,R\sin\phi_2],
$$

and its reference-sphere surface area equals the Euclidean area of that rectangle:

$$
\operatorname{area}(S)=\operatorname{area}(Q)
=R^2\Delta\lambda(\sin\phi_2-\sin\phi_1)>0.
$$

## Derivation

The [spherical coordinate norm identity](../spherical-point-norm-sq.md) places $P(\phi,\lambda)$ on the sphere of radius $R$. The third coordinate of $P$ determines $\phi$, since sine is strictly increasing on the latitude interval. The first two then determine longitude modulo $2\pi$; the single-chart restriction makes its representative unique. Likewise, $x$ is strictly increasing in $\lambda$ and $y$ is strictly increasing in $\phi$, giving the claimed image rectangle.

For the surface-area definition above, differentiate:

$$
P_\phi=R(-\sin\phi\cos\lambda,-\sin\phi\sin\lambda,\cos\phi),
\qquad P_\lambda=R(-\cos\phi\sin\lambda,\cos\phi\cos\lambda,0).
$$

These vectors are orthogonal, with norms $R$ and $R\cos\phi$. Thus $\|P_\phi\times P_\lambda\|=R^2\cos\phi>0$. The density is continuous on the compact rectangle, hence integrable. Write its [product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md), then apply the [integral of a derivative](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) to sine:

$$
\operatorname{area}(S)
=\int_{\lambda_1}^{\lambda_2}\int_{\phi_1}^{\phi_2}R^2\cos\phi\,d\phi\,d\lambda
=R^2\Delta\lambda(\sin\phi_2-\sin\phi_1).
$$

The rectangle has width $R\Delta\lambda$ and height $R(\sin\phi_2-\sin\phi_1)$, whose product is the same number. This proves the finite-cell equality, not merely an infinitesimal Jacobian identity.

The [canonical spherical grid-cell result](../area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md) uses this expression when $\Delta\lambda=2\pi/m$. It establishes nonnegative weights and their global sum for an ordered latitude partition; the finite-cell equality identifies those weights with spherical patch and projected rectangle areas.

## Example: two equal-angular cells

Use the same longitude interval for a low-latitude cell $A$ with $\phi\in[0,\pi/6]$ and a higher cell $B$ with $\phi\in[\pi/6,\pi/3]$. These are the $0$–$30^\circ$ and $30$–$60^\circ$ latitude bands. Their areas are

$$
A_A=\tfrac12R^2\Delta\lambda,\qquad
A_B=\tfrac{\sqrt3-1}{2}R^2\Delta\lambda,\qquad
\frac{A_A}{A_B}=\frac{\sqrt3+1}{2}\approx1.36603.
$$

Counting each as one incorrectly assigns relative areas $1:1$. Within their union, the normalized weights are $1/\sqrt3\approx0.57735$ and $1-1/\sqrt3\approx0.42265$. The map rectangles have equal widths but different heights. Follow the [raster-summary example](README.md#when-does-counting-cells-measure-land-area) to use these weights rather than equal counts.

## Example: equal area is not equal length or angle

At an interior latitude, ground length per radian is $R$ along a meridian and $R\cos\phi$ along a parallel. The corresponding map lengths per radian are $R\cos\phi$ and $R$. Hence the meridional and parallel scale factors are

$$
h=\cos\phi,\qquad k=\frac1{\cos\phi},\qquad hk=1.
$$

The meridian and parallel directions stay perpendicular, so their area factor is $hk$. At $\phi=\pi/3$, northward lengths are scaled by $1/2$ and eastward lengths by $2$. Two perpendicular unit tangent directions with east/north components $(1,1)/\sqrt2$ and $(-1,1)/\sqrt2$ map to $(2,1/2)/\sqrt2$ and $(-2,1/2)/\sqrt2$. Their dot product is $-15/8$, not zero. Thus even though the graticule still crosses at right angles, general angles are not preserved. At the equator the local scale factors are both one.

## Boundaries and model limits

The strict latitude bounds make the map a well-defined bijection on a regular spherical patch. The area formula extends to polar edges by continuity, but a pole has no unique longitude and no single-valued projected position. The parallel scale factor is undefined there. A region crossing the chosen longitude seam must be split into chart pieces before using the rectangle argument.

These formulas are exact for a sphere and a map expressed in the same length unit, at nominal scale one. A further uniform map reduction by a factor $q>0$ multiplies planar areas by $q^2$ and must be undone before comparison. The formula is not an ellipsoidal result or terrain-slope area; ellipsoidal geodesy remains a graduate signpost.

## Expansion

Proof prerequisites:

- [Spherical coordinate norm identity](../spherical-point-norm-sq.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Remarks

**The source's claims beyond the statement above.**

J. P. Snyder, *Map Projections: A Working Manual*, USGS Professional Paper 1395 (1987), §10, p. 77, after (10-2b): when (λ − λ₀) falls outside ± 180°, adding or subtracting 360° brings it back within that range.

## Sources

- J. P. Snyder, [*Map Projections: A Working Manual*, USGS Professional Paper 1395 (1987)](https://pubs.usgs.gov/pp/1395/report.pdf), §10 “Cylindrical Equal-Area Projection,” pp. 76–85: p. 77, equal-area property and sine-spaced parallels; “Formulas for the sphere,” equations (10-1), (10-2), (10-2a), (10-2b), specialized to standard parallel $0$; p. 77, after (10-2b), reduction of $\lambda-\lambda_0$ to within $\pm180^\circ$; §4 “Scale variation and angular distortion,” beginning p. 20.
- OpenStax, [*Calculus Volume 3*, §6.6 “Surface Integrals”](https://openstax.org/books/calculus-volume-3/pages/6-6-surface-integrals), equation (6.18), for the parametric surface-area definition used in the derivation.
- Penn State GEOG 160, [§2.3 “What are Map Projections?”](https://courses.ems.psu.edu/geog160/node/1918), equal-area and conformality discussion, for the curricular comparison.
