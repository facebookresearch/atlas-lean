# Geodetic latitude on an ellipsoid of revolution

Let $a\geq b>0$, and let $p=(x,y,z)$ satisfy

$$
\frac{x^2+y^2}{a^2}+\frac{z^2}{b^2}=1.
$$

The Cartesian axes are centered on this reference ellipsoid, with positive $z$ toward the north pole. Write $n=(x/a^2,y/a^2,z/b^2)$ for its outward normal direction at $p$; the surface equation implies $n\neq0$.

**Definition.** The geodetic latitude of $p$ is the real-valued function

$$
\phi_{a,b}(p)=\arcsin\!\left(\frac{n_z}{\|n\|}\right)
=\arcsin\!\left(\frac{z/b^2}{\sqrt{x^2/a^4+y^2/a^4+z^2/b^4}}\right),
$$

where $\arcsin:[-1,1]\to[-\pi/2,\pi/2]$ is its principal branch and the angle is in radians. Since $|n_z|\leq\|n\|$, the argument is in its domain. This is the signed angle of the outward normal above the equatorial plane: positive for $z>0$, negative for $z<0$, and zero for $z=0$. The north and south poles have latitudes $\pi/2$ and $-\pi/2$, respectively.

## Scope

The input is a point **on** the reference ellipsoid. The definition is not a height-dependent coordinate-conversion algorithm or a datum transformation. The reading route compares it with [geocentric latitude and the spherical model](README.md#reference-surfaces-and-latitudes).

## Depends on

None.

## Proof depends on

None.

## Sources

- J. P. Snyder, [*Map Projections: A Working Manual*, USGS Professional Paper 1395 (1987)](https://pubs.usgs.gov/pp/1395/report.pdf), §2 “Longitude and latitude,” pp. 8–10, for the latitude range and north/south convention; §3 “The datum and the Earth as an ellipsoid,” pp. 11–19, especially “Auxiliary latitudes,” p. 13, for geodetic latitude as the angle made by the ellipsoid normal with the equatorial plane. The formula writes that signed normal angle using the principal inverse sine.
- Penn State GEOG 160, [§2.4 “The Nearly Spherical Earth”](https://courses.ems.psu.edu/geog160/node/1915), especially §2.4.1, for the reference-ellipsoid context.
