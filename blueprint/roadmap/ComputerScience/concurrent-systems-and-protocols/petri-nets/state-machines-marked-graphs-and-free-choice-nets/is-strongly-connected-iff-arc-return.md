# Connected and strongly connected nets

A connected net is strongly connected if and
only if every arc has a directed return path. Arcs are exactly the positive-weight pairs on
`P ⊕ T`. The net is finite and nonempty by `PlaceTransitionNet`; neither sort individually
has to be inhabited, allowing the single-node case. Esparza's narrower convention for marked
Petri nets additionally requires connectedness and an inhabited place and transition sort;
those restrictions are not needed for this structural characterization.

J. Esparza, *Petri Nets*, lecture notes, version of 18 June 2019, §1.2, p. 14,
Proposition 1.2.4(2) and the preceding definitions and remarks; Definition 1.3.8, p. 16.
https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf
