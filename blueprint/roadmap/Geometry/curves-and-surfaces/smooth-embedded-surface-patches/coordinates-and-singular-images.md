# Where surface coordinates break down

Failure of a parametrisation need not mean failure of embeddedness. The coordinate poles of a sphere admit regular graph charts, whereas no change of coordinates turns the vertex of a double cone into a surface point: its punctured neighbourhood has two components. The examples below apply this distinction to graphs, equations and surfaces of revolution.

## Expansion

- The six signed coordinate hemispheres cover the unit sphere by graphs over open unit discs. The poles where longitude fails are interior points of two such graph patches (one at each pole). Compactness rules out a single chart from an open plane set onto the whole sphere.
- For the sphere of radius one centred at $(0,0,1)$, the map $(u,v)\mapsto 2(u,v,1)/(1+u^2+v^2)$ covers exactly the complement of the origin. Its inverse sends $(x,y,z)$ to $(x/z,y/z)$, the intersection of its ray from the origin with $z=1$.
- Scaling the three axes of the unit sphere by $a,b,c>0$ gives an embedded ellipsoid. Its quadratic equation has nonzero gradient on the level, so the deformed charts and the implicit graphs describe the same subset.
- The level $x^2+y^2-z^2=k$ is connected and regular for $k>0$, and has two regular components for $k<0$. At zero, removing the vertex from a small conical neighbourhood disconnects it, unlike a punctured disc. By contrast $z^2=0$ has vanishing gradient all along a smooth plane: failure of one equation is not a singularity test.
- For an embedded regular profile $(r(t),z(t))$ with $r>0$, revolving it gives two independent directions: the rotated meridian velocity and the circular velocity. A closed simple profile gives an embedding from the profile circle times the angle circle; local angular intervals, not the whole periodic plane, give charts.
- If the profile is a circle of radius $b$ centred at $(a,0)$ with $0<b<a$, the image is the regular level $(\sqrt{x^2+y^2}-a)^2+z^2=b^2$ off the rotation axis. This identifies the ring torus smoothly with two circles in product, not isometrically with their flat product metric.
- The image of the unit sphere under $(x,y,z)\mapsto(yz,zx,xy)$ factors through antipodal identification, but does not give an embedded projective plane in three-space: at the origin the image approaches along three independent axis directions.

## Depends on

- [Recognising a sheet in a subset of space](recognising-a-sheet.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§8B, 8E–G, pp. 77–81 and the hints on pp. 193–194](https://arxiv.org/pdf/2012.11814v7#page=77).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§1.1.4, Examples 1.15–1.16, p. 10](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=18).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [Exercises E.24, E.35 and E.63(2), pp. 40, 42 and 84](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=40).
- J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, I, 9 October 2025, [§8.1, Example 8.1, p. 225; §14.2, pp. 412–413](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=225).
