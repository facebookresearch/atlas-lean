# Upper hull chains

`IsUpperHull ps H` says the list `H` is the upper hull chain of
the finite point set `ps`: `H` runs from the leftmost to the rightmost point of `ps` through
input points with strictly increasing $x$-coordinates, every point of `ps` lies on or below
each directed edge, turns are strict right turns, and the vertices are exactly the hull
vertices on or above the line through the endpoints.
