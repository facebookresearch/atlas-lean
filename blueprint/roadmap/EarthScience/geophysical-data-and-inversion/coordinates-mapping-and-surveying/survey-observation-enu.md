# Survey Observation enu

In a fixed right-handed orthonormal east–north–up frame, an idealized observation with
slope distance `s > 0`, zenith `0 < z < π` from up, and azimuth `0 ≤ α < 2π` clockwise
from north determines the offset `F = (s sin z sin α, s sin z cos α, s cos z)` and target
`P = O + b.repr.symm F`. Its slope norm is `s`, its angle from up is `z`, and its horizontal
part has positive length `s sin z` and direction `A α = cos α • north + sin α • east`.
The azimuth is the unique representative in `[0, 2π)` of this horizontal direction.

The spherical-coordinate equalities substitute `ρ = s`, `φ = z`, `θ = π / 2 - α` into
OpenStax's formulas, with east as `x` and north as `y`. Right-handedness is the positive
column determinant relative to the ambient standard basis. The cross product of north
with east is negative up. More generally, `A 0 = north`, its derivative at zero is east,
and `A t` crossed with its derivative is negative up at every `t`: increasing azimuth
turns clockwise when viewed from the positive up axis towards the origin.

Up is the chosen local vertical and north the declared horizontal reference. All lengths
use one common unit. Trigonometric arguments are radians; multiply degree readings by `π / 180`.
The horizontal distance here is local Euclidean distance and is not automatically a map-grid
or ellipsoidal distance; field interpretation also requires reference-surface and datum context.

## Sources

- Penn State GEOG 160, §5.5, §§5.5.1–5.5.3, https://courses.ems.psu.edu/geog160/node/1926; University of Texas at Tyler, CENG 2336 Geomatics, Fall 2026 syllabus, outcomes 2–3 and the distance/angle lecture topics; OpenStax, *Calculus Volume 3*, §2.7, Theorem 2.16, "Converting among Spherical, Cylindrical, and Rectangular Coordinates", https://openstax.org/books/calculus-volume-3/pages/2-7-cylindrical-and-spherical-coordinates. The sources give the forward coordinates and the clockwise-from-north azimuth convention; they do not state the moving-frame identities.
