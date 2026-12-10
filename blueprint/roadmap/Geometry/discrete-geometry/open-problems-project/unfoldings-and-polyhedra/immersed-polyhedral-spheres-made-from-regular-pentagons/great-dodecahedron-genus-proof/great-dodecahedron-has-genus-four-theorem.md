# The abstract surface of the great dodecahedron has genus four

The abstract regular map of the great dodecahedron is orientable of genus four. It has 12 vertices, 30 edges, and 12 pentagonal faces.

## Depends on

- A regular map on a closed orientable surface, with genus and Euler characteristic measured on the abstract surface.
- The vertices, edges and faces are those of the abstract map; intersections in a geometric picture are not additional cells of that map.
- The [Euler characteristic](../../../../../../ComputerScience/computational-geometry/closed-combinatorial-surface-meshes/chi.md) uses the abstract mesh's cell counts.

## Proof depends on

- [Pentagon attachments and vertex links](pentagon-attachments-and-vertex-links.md) construct the closed, connected surface and give its three cell counts.
- [Orientability of the neighbor-pentagon map](orientability-of-the-neighbor-pentagon-map.md) supplies orientability.
- For a connected closed orientable surface, Euler characteristic and genus satisfy $\chi=2-2g$.

## Expansion

Use the icosahedral edge graph and the twelve pentagonal attachments of the abstract map. Their cell count gives $\chi=12-30+12=-6$. Since the surface is closed, connected and orientable, the equation $2-2g=-6$ gives $g=4$.

## Remarks

The authors note that faces intersect in Figure 3.4, so that picture is not an embedding. [TOPP 72](https://topp.openproblem.net/p72) gives the great dodecahedron as a related non-spherical example and records $V-E+F=-6$. The counts above are for the abstract map, not a subdivision of the intersecting picture. This is not an example of the abstract sphere required by the [open question](../immersed-pentagon-spheres-from-dodecahedra.md).

## Sources

- Antonio J. Breda d’Azevedo and Gareth A. Jones, [“Platonic Hypermaps”](https://www.maths.tcd.ie/EMIS/journals/BAG/vol.42/no.1/b42h1br2.pdf), *Beiträge zur Algebra und Geometrie* 42 (2001), no. 1, 1–37, Sections 3 and 5 and Figure 3.4.
