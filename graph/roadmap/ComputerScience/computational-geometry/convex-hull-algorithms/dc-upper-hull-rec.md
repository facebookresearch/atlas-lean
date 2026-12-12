# Divide-and-conquer recursion

On at most three points use brute force; otherwise split
the input after its first $\lfloor n/2 \rfloor$ points, recurse on both halves, and merge the two
returned chains. Returns the merged chain and the total number of orientation tests; splitting is
free in the orientation-test count (the running-time model charges it in `dcUpperHullRecTime`).
`dcUpperHull` calls it on the input sorted by $x$-coordinate.
