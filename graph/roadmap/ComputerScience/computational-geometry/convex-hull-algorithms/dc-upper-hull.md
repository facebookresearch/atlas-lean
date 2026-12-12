# Divide-and-conquer upper-hull algorithm

Sort the input points by $x$-coordinate and
return the result of `dcUpperHullRec` on the sorted list: a chain and the number of orientation
tests performed; sorting is free in the orientation-test count (the running-time model charges
it in `dcUpperHullTime`). `divideAndConquerUpperHull` states that the chain is an upper hull chain
of the input only for a nonempty input with distinct $x$-coordinates and no three points on a
line.
