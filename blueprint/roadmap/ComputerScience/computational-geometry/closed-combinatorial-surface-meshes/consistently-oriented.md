# Consistent orientation

The faces as listed are consistently oriented: every directed edge
is used by at most one face, and its reverse by some face. For a mesh with `ClosedSurface` this says
the faces are coherently oriented: the two faces at each edge traverse it in opposite directions.
On a raw mesh it is only this test of the listed orientation, which fails when two faces use the
same directed edge or a face uses a directed edge whose reverse no face uses; reversing faces may
repair either failure (`Orientable`). The faces need not be valid polygons, and one face may supply
both directions of an edge.
