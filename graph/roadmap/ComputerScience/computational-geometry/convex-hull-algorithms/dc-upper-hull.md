# Divide-and-conquer upper hull

Sort the input points by $x$-coordinate and run the
divide-and-conquer recursion. Returns the upper hull chain and the number of orientation tests
performed; sorting is free in the orientation-test count (the running-time model charges it in
`dcUpperHullTime`).
