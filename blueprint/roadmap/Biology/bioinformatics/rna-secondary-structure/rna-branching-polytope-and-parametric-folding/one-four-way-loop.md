# One four-way loop

A plane tree `t` has one four-way loop if its root has exactly one
child (`rootDegree t = 1`), no non-root vertex has exactly one child (`nonRootCount 1 t = 0`),
exactly one non-root vertex has exactly three children (`nonRootCount 3 t = 1`), and no non-root
vertex has four or more children: one helix in the exterior loop, no internal loops or bulges,
one 4-way multiloop, and all other multiloops 3-way.
