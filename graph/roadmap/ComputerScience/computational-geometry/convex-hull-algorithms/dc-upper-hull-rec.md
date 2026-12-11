# Divide-and-conquer recursion

On at most three points use brute force; otherwise split
the $x$-sorted input after $\lfloor n/2 \rfloor$ points, recurse on both halves, and merge the
resulting upper hulls. Returns the merged chain and the total number of orientation tests;
splitting is free in the orientation-test count (the running-time model charges it in
`dcUpperHullRecTime`).
