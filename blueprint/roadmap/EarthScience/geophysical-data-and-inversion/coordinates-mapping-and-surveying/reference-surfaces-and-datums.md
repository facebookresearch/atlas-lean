# Reference surfaces, latitudes and datums

A coordinate tuple describes a position only after its reference surface, datum, axes and units are known. The spherical model and ellipsoidal model below are distinct; a map projection changes the coordinate representation, not the datum by itself.

Use a right-handed Cartesian frame centered on the reference surface, with $z$ toward the north pole and longitude measured eastward from a chosen prime meridian. Lengths use one common unit. Angles in formulas are radians.

For $R>0$ the reference sphere is $S_R=\{p\in\mathbb R^3:\|p\|=R\}$. Its latitude–longitude parametrization is

$$
P(\phi,\lambda)=R(\cos\phi\cos\lambda,\cos\phi\sin\lambda,\sin\phi),
\qquad -\pi/2\leq\phi\leq\pi/2.
$$

The [spherical coordinate norm identity](../spherical-point-norm-sq.md) verifies that these points lie on $S_R$. Longitude is periodic modulo $2\pi$ and undefined at a pole; select real representatives in one open interval of length $2\pi$ for a longitude chart away from the poles.

For $a\geq b>0$ the reference ellipsoid of revolution is

$$
E_{a,b}=\left\{(x,y,z):\frac{x^2+y^2}{a^2}+\frac{z^2}{b^2}=1\right\},
\qquad f=\frac{a-b}{a},\qquad e^2=\frac{a^2-b^2}{a^2}.
$$

Here $f$ is flattening and $e$ is the nonnegative first eccentricity. The sphere is the case $a=b$. For a point on the ellipsoid, **geocentric latitude** is the angle of its position vector above the equatorial plane; **geodetic latitude** is the angle of the outward normal above that plane. A vector in the normal direction is $(x/a^2,y/a^2,z/b^2)$. On the sphere the two directions, hence the two latitudes, agree; in general they do not. This definition concerns points on the reference surface, not a height-dependent conversion algorithm.

In the static model, a **geodetic datum** specifies how a reference ellipsoid is positioned and oriented relative to the Earth. A realized reference frame ties coordinates to observations; coordinates in time-dependent frames also need an epoch. A **coordinate reference system** combines a datum with a coordinate system, including axes, axis order and units. A geographic system uses latitude and longitude; a projected system adds the projection and its parameters. Neither an ellipsoid name nor the word “meters” alone specifies a CRS.

A **geoid** is a gravity equipotential surface used to approximate mean sea level, not a sphere or ellipsoid. A vertical datum is the reference for heights; the height type and datum must be declared separately. The geometric ellipsoid normal need not coincide with the gravity-defined plumb vertical.

## Area convention for the spherical model

For a smooth one-to-one regular surface patch $r:D\to\mathbb R^3$, with continuous partial derivatives and $r_u\times r_v\neq0$, use the standard parametric surface area

$$
\operatorname{area}(r(D))=\iint_D\|r_u\times r_v\|\,du\,dv.
$$

For a compact parameter rectangle lying inside a regular chart, the density is continuous and the integral is finite. This is the textbook surface-area definition, not the volume Jacobian in three-dimensional spherical coordinates. The projection capstone computes this density for $P$ rather than defining its desired answer as “area.”

## Scope

The sphere is an approximation to the Earth, while identities within that model are exact. Replacing $R$ by an ellipsoid's semimajor axis does not turn a spherical projection into an ellipsoidal one. Ellipsoidal geodesics, datum transformations, frame realization and orthometric-height reductions are graduate signposts, not results asserted here.

## Depends on

- [Spherical coordinate norm identity](../spherical-point-norm-sq.md)

## Proof depends on

- [Spherical coordinate norm identity](../spherical-point-norm-sq.md)

## Sources

- J. P. Snyder, [*Map Projections: A Working Manual*, USGS Professional Paper 1395 (1987)](https://pubs.usgs.gov/pp/1395/report.pdf), §2 “Longitude and latitude,” p. 8; §3 “The datum and the Earth as an ellipsoid,” pp. 11–19, including “Auxiliary latitudes.”
- Penn State GEOG 160, [§2.2 “The Need for Coordinate Systems”](https://courses.ems.psu.edu/geog160/node/1914), and [§2.4 “The Nearly Spherical Earth”](https://courses.ems.psu.edu/geog160/node/1915), especially §§2.4.1–2.4.2.
- OpenStax, [*Calculus Volume 3*, §6.6 “Surface Integrals”](https://openstax.org/books/calculus-volume-3/pages/6-6-surface-integrals), “Surface Area of a Parametric Surface,” equation (6.18).
