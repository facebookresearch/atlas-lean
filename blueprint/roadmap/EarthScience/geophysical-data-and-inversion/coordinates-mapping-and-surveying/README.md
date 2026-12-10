# Coordinates, mapping and surveying

This undergraduate route moves from coordinate conventions to observations, map distortion and area-weighted raster summaries. It uses a spherical Earth model for the capstone. Its areas are reference-surface areas, not terrain areas including slopes.

## Reading route

1. **Coordinates and datums.** Read the [reference-surface comparison](#reference-surfaces-and-latitudes), the [geodetic latitude definition](geodetic-latitude.md), and the [datum context](#datums-and-coordinate-reference-systems). Identify the surface, latitude convention, prime meridian, units, axis order and datum before comparing two coordinate tuples. A projection changes the coordinate representation; it does not by itself transform the datum.
2. **Distance and angle.** Read [Local survey observations](local-survey-observations.md). Work in a fixed orthonormal east–north–up frame and distinguish a measured slope distance from a horizontal distance and a map-grid distance. For planar triangle calculations, use the [triangle geometry reading guide](../../../Geometry/euclidean-geometry/triangle-geometry/reading-guide.md), not spherical formulas.
3. **Positioning and uncertainty.** Follow the [GNSS pseudorange derivative](../gnss-pseudorange-positioning/gnss-directional-derivative.md) and [first-order propagation of correlated measurement uncertainty](../../../Physics/quantities-and-measurement/propagation-of-measurement-uncertainty/measurement-function-linearized-variance.md). The GNSS clock term is a length, and the derivative excludes a receiver coinciding with its satellite. The covariance formula is exact for a linearization; applying it to a nonlinear observation map is an approximation. Repeated measurements do not remove datum error or a systematic instrument bias.
4. **Projection and area.** Read the [Lambert cylindrical equal-area capstone](lambert-cylindrical-equal-area.md). Derive the image rectangle and the sphere's area integral. Then compare the two equal-angular cells. Connect this to the [canonical spherical grid-cell weights](../area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md); do not confuse the weights' algebraic telescoping identity with the projection's geometric area argument.
5. **Raster summaries.** Apply the recipe below. Use [constant preservation](../spatial-interpolation-weights/interpolation-preserves-constant.md) and [range preservation](../spatial-interpolation-weights/interpolation-mem-range.md) as sanity checks, not as claims that interpolation recovers the unknown field.

## Reference surfaces and latitudes

Use a right-handed Cartesian frame centered on the reference surface, with positive $z$ northward, a declared prime meridian, common length units and angles in radians. For $R>0$, the reference sphere is $\{p:\|p\|=R\}$; the [spherical coordinate norm identity](../spherical-point-norm-sq.md) shows that its latitude–longitude formula lands on this sphere. Longitude is periodic modulo $2\pi$ and undefined at a pole, so the capstone chooses representatives inside one longitude chart.

For $a\geq b>0$, an ellipsoid of revolution has equation $(x^2+y^2)/a^2+z^2/b^2=1$, flattening $f=(a-b)/a$ and squared first eccentricity $e^2=(a^2-b^2)/a^2$. For a point $p=(x,y,z)$ on this surface, its **geocentric latitude** is $\arcsin(z/\|p\|)\in[-\pi/2,\pi/2]$, the signed angle of the position vector above the equatorial plane. Its [**geodetic latitude**](geodetic-latitude.md) is the corresponding signed angle of the outward normal. Both are positive north of the equator and negative south of it. On the sphere ($a=b$) the normal and position directions agree; on an oblate ellipsoid they generally differ. Snyder §§2–3 give these surface and latitude conventions.

The spherical approximation has exact identities within its own model. Substituting an ellipsoid's semimajor axis for $R$ does not make a spherical projection an ellipsoidal one.

## Datums and coordinate reference systems

A coordinate tuple is interpretable only with its reference surface, datum, axes and units. In the static model, a **geodetic datum** specifies how a reference ellipsoid is positioned and oriented relative to the Earth. The ellipsoid's shape alone does not specify that placement. Snyder §3 and GEOG 160 §2.4.2 describe this distinction.

For field data, record the datum, latitude convention, coordinate system, axis order and units. For projected coordinates, also record the projection and its parameters. A projection changes the coordinate representation, not the datum by itself. Geographic and projected coordinate reference systems should therefore not be identified by an ellipsoid name or the word “meters” alone. This is interpretation guidance, not a datum-transformation algorithm.

## When does counting cells measure land area?

Let a finite collection of disjoint cells cover the region of interest up to boundaries of zero area. For cell $i$, let $A_i\geq 0$ be its reference-surface area, and let $m_i\in[0,1]$ be the fraction of that area included by a land mask. A binary mask is the special case $m_i\in\{0,1\}$. With

$$
A=\sum_i m_i A_i>0,\qquad w_i=\frac{m_i A_i}{A},
$$

define the area-weighted mean of cell values $v_i$ by

$$
\bar v_A=\sum_i w_i v_i.
$$

The weights are nonnegative and sum to one, so a constant is preserved and the mean lies between the sample minimum and maximum. These are the normalized-weight constant and range properties. The mean equals the true spatial mean if each $v_i$ is the mean over the included part of its cell, or if the field is constant there. A center sample, partial-cell mask and resampling method introduce separate modeling errors. No-data cells must be excluded with a declared denominator, not silently assigned zero.

If all **included whole cells** have the same surface area $a>0$, a binary land count $N$ gives $Na$ and the unweighted mean over them is appropriate. Equal map-cell area gives that premise only for an equal-area projection at a known common scale and for cells inside its valid coverage. Partial cells require fractions. A uniform latitude–longitude grid has equal angular sizes, not generally equal surface areas.

For the capstone's equally wide cells at $0$–$30^\circ$ and $30$–$60^\circ$, the normalized area weights are

$$
w_1=\frac{1}{\sqrt{3}},\qquad w_2=1-\frac{1}{\sqrt{3}}.
$$

If their values are $10$ and $40$, the area-weighted mean is $40-10\sqrt{3}\approx22.67949$, not the equal-count mean $25$. If the first whole cell is land and the second water, the reference-surface land fraction is $1/\sqrt{3}\approx0.57735$, not $1/2$. An equal-area raster must still represent the correct mask and sample support; the name of a projection cannot fix those errors.

## Graduate signposts

Ellipsoidal geodesics, datum transformations and precise grid-to-ground reductions require a different model; the spherical result does not establish them. Spatial inverse problems begin with [the travel-time null space](../null-space-in-travel-time-tomography/travel-time-same-iff-nullspace.md), but identifiability, stability and regularization go beyond this route.

## Articles

- [Geodetic latitude on an ellipsoid of revolution](geodetic-latitude.md)
- [Local survey observations](local-survey-observations.md)
- [Lambert cylindrical equal-area capstone](lambert-cylindrical-equal-area.md)

## Differential leveling between benchmarks

- [Differential leveling run between benchmarks](differential-leveling-run.md)
- [Length-proportional closure adjustment of a leveling run](length-proportional-closure-adjustment.md)
- [Exercise: reducing and closing a benchmark run](benchmark-run-worked-exercise.md)

## Sources

- Penn State GEOG 160: [§2.2, Coordinate Systems](https://courses.ems.psu.edu/geog160/node/1914), [§2.4, The Nearly Spherical Earth](https://courses.ems.psu.edu/geog160/node/1915), [§2.3, Map Projections](https://courses.ems.psu.edu/geog160/node/1918), [§4.5, Vector Versus Raster](https://courses.ems.psu.edu/geog160/node/1935), [§5.1, Geospatial Data Quality](https://courses.ems.psu.edu/geog160/node/1922), and [§7.3.2, Spatial Resolution](https://courses.ems.psu.edu/geog160/node/1959).
- University of Texas at Tyler, [CENG 2336 Geomatics, Fall 2026](https://www.uttyler.edu/archive/syllabi/college-of-engineering/civil-and-construction-engineering-and-management/civil-engineering/fall-2026/ceng-2336-031-hazirbaba-fall-2026.pdf), course outcomes 2, 3 and 7.
- J. P. Snyder, [*Map Projections: A Working Manual* (1987)](https://pubs.usgs.gov/publication/pp1395), §2, pp. 8–10; §3, pp. 11–19 (including auxiliary latitudes, p. 13); §§4 and 10.

- [Geodetic latitude](geodetic-latitude-2.md)
- [Survey Observation Offset](survey-observation-offset.md)

- [Survey Observation enu](survey-observation-enu.md)
