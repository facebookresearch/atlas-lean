# Shape of a face in the crossing-segment trapezoidal map

Let $S$ be a finite set of segments in general position in the closed unit square: each segment lies in $[0,1]^2$ and its first endpoint lies strictly to the left of its second; two distinct segments meet in at most one point, and such a point is an endpoint of both or has abscissa strictly between the endpoint abscissas of each; no three distinct segments share a point; and two distinct events (endpoints of segments, and points on two distinct segments) have distinct abscissas.

Then every face $F$ of the [trapezoidal map of $S$](trapezoidal-map-of-possibly-crossing-segments.md) is a trapezoid, possibly a triangle: there are $l < r$ and functions $a, b$ such that $F$ is the set of points $(x, y)$ with $l < x < r$ and $a(x) < y < b(x)$; on $[l, r]$ the graph of $a$ lies on one support and the graph of $b$ on another, each support being a segment of $S$ or one of the horizontal sides $y = 0$, $y = 1$ of the square, and $a(x) \le b(x)$; and $a(l) < b(l)$ or $a(r) < b(r)$.

## Sources

- *Computational Geometry*, lecture notes, ETH Zürich (CG 2013), Chapter 10 (Trapezoidal maps), <https://ti.inf.ethz.ch/ew/courses/CG/lecture/Chapter%2010.pdf>: Section 10.1, the general-position assumptions, Definition 10.1 and the paragraph after it.
