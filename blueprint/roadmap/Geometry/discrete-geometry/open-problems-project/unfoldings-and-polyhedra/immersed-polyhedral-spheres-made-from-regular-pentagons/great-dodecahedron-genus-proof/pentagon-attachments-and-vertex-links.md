# Pentagon attachments and vertex links of the great dodecahedron

Start with the edge graph of an icosahedron. For each original vertex $x$, attach a pentagonal disk $P_x$ along the cyclic link of $x$ in the original triangular surface. The resulting complex is the abstract great dodecahedral map, with 12 vertices, 30 edges and 12 faces. At every vertex its link is a cycle of length five, with the order of the incident edges obtained by stepping two at a time around the original icosahedral order.

## Depends on

- The surface of a regular icosahedron is a triangulated sphere, with 12 vertices, 30 edges, and a five-cycle as each vertex link.
- The [surface mesh](../../../../../../ComputerScience/computational-geometry/closed-combinatorial-surface-meshes/mesh.md) reads each polygon's vertices cyclically. The [closed surface criterion](../../../../../../ComputerScience/computational-geometry/closed-combinatorial-surface-meshes/closed-surface.md) uses edge incidence and vertex links.
- A link here records incidences in the abstract cell structure, not intersections in a drawing in three-dimensional space.

## Proof depends on

- Breda d’Azevedo and Jones, §3, give the pentagon attachments and the doubled cyclic order around a vertex.

## Expansion

An old edge $uv$ lies on the link of $x$ exactly when $uvx$ is one of the original triangles. There are two original triangles on $uv$, so exactly two pentagonal sides are glued along that edge.

Fix a vertex $v$, and index its original neighbors as $a_0,\ldots,a_4$ in cyclic order, with subscripts modulo five. The pentagons containing $v$ are $P_{a_i}$. At the corner of $P_{a_i}$ at $v$, the incident sides are $v a_{i-1}$ and $v a_{i+1}$, because they come from the two original triangles sharing $v a_i$. Thus the new link joins the two side labels $i-1$ and $i+1$. Its cyclic order can be read as $0,2,4,1,3$; it is one cycle, not several components. The two-side incidence at each edge and the single-cycle link at each vertex make the complex a closed surface. It is connected because the original edge graph is connected. The attachment adds only one disk per original vertex and retains the old vertices and edges, giving the stated counts.

## Sources

- Antonio J. Breda d’Azevedo and Gareth A. Jones, [“Platonic Hypermaps”](https://www.maths.tcd.ie/EMIS/journals/BAG/vol.42/no.1/b42h1br2.pdf), *Beiträge zur Algebra und Geometrie* 42 (2001), no. 1, 1–37, §3, Table 2 and pp. 6–7, Figure 3.4 and the description of the rotation-doubling operation.
