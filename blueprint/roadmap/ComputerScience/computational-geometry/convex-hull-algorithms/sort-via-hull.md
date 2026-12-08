# Sort Via Hull

Sorting by convex hull: lift the input to the parabola, run the hull algorithm,
rotate its cyclic output to the least-`x` vertex and project to `x`-coordinates.

Cost model: one unit per list element per linear pass. Lifting scans the input once;
locating the minimum scans the cycle twice (project then locate); rotation and
projection scan it a constant number of further times, for `8 * xs.length` units
beyond the hull call itself.
