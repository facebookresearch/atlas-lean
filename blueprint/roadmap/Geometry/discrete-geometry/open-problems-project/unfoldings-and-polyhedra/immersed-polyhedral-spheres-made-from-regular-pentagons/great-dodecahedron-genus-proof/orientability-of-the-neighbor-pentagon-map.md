# Orientability of the neighbor-pentagon map

The closed surface obtained by attaching the neighbor pentagons of the icosahedron to its edge graph is orientable.

## Depends on

- [Pentagon attachments and vertex links](pentagon-attachments-and-vertex-links.md) specify the abstract cell structure and show that it is a closed surface.
- [Orientability](../../../../../../ComputerScience/computational-geometry/closed-combinatorial-surface-meshes/orientable.md) for a closed mesh is the existence of consistent face orientations.
- The closed star of a vertex on the icosahedral sphere is the union of the triangular faces incident with that vertex; its boundary is the link cycle used for the new pentagon.

## Proof depends on

- An orientation of a polygonal cellulation of a surface can be specified by consistently orienting its faces: their boundary directions must be opposite along each common edge.

## Expansion

Orient the original icosahedral sphere. Give the pentagon $P_x$ the boundary direction of the closed star of $x$ in that sphere. Suppose the two old triangles at edge $uv$ are $uvx$ and $uvy$. The new pentagons on $uv$ are $P_x$ and $P_y$. Their directions on $uv$ are inherited from the respective oriented triangles $uvx$ and $uvy$, which induce opposite directions there because they meet along an edge of the oriented sphere. This holds at every edge, so the face orientations fit together on the new surface.

This is an incidence proof of the orientability asserted in the source; the source uses radial projection to a branched covering of the sphere. Neither argument requires the picture to be an embedding of the new surface.

## Sources

- Antonio J. Breda d’Azevedo and Gareth A. Jones, [“Platonic Hypermaps”](https://www.maths.tcd.ie/EMIS/journals/BAG/vol.42/no.1/b42h1br2.pdf), *Beiträge zur Algebra und Geometrie* 42 (2001), no. 1, 1–37, §§3 and 5.3; the orientability and pentagon attachments are given there, and the orientation by vertex stars is derived here.
