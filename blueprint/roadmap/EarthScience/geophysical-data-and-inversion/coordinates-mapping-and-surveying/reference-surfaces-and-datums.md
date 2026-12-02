# Reference surfaces and latitude conventions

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

## Model scope

The sphere is an approximation to the Earth, while identities within that model are exact. Replacing $R$ by an ellipsoid's semimajor axis does not turn a spherical projection into an ellipsoidal one. For the interpretation of field coordinates, see the reading route's [datum and coordinate-system context](README.md#datums-and-coordinate-reference-systems).

## Depends on

- [Spherical coordinate norm identity](../spherical-point-norm-sq.md)

## Proof depends on

- [Spherical coordinate norm identity](../spherical-point-norm-sq.md)

## Sources

- J. P. Snyder, [*Map Projections: A Working Manual*, USGS Professional Paper 1395 (1987)](https://pubs.usgs.gov/pp/1395/report.pdf), §2 “Longitude and latitude,” p. 8; §3 “The datum and the Earth as an ellipsoid,” pp. 11–19, including “Auxiliary latitudes,” p. 13.
- Penn State GEOG 160, [§2.2 “The Need for Coordinate Systems”](https://courses.ems.psu.edu/geog160/node/1914), and [§2.4 “The Nearly Spherical Earth”](https://courses.ems.psu.edu/geog160/node/1915), especially §§2.4.1–2.4.2.
