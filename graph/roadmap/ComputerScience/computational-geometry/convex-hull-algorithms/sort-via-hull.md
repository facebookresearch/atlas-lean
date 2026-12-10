# Sort Via Hull

Sorting by convex hull: lift the input to the parabola, run the hull algorithm,
rotate its cyclic output to the least-`x` vertex and project to `x`-coordinates.

The cost model charges `8 * xs.length` in addition to the time reported by the hull call. This is a
stipulated overhead, not a count of operations performed by the list functions.
