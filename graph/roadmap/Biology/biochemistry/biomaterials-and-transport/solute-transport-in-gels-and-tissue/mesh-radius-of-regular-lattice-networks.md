# Mesh radius of regular lattice networks

For zero-thickness straight chains of length $\xi$ on the ideal lattices of junction functionality $f = 4, 6, 8$, the inscribed radius of the specified projected mesh portal is $r_m = \tfrac{\sqrt6}{3}\xi$, $\tfrac12\xi$ and $\tfrac{\sqrt2}{4}\xi$ respectively.

Model a network as rigid, zero-thickness straight chains of length $\xi > 0$ joined at junctions arranged on ideal lattices built from regular tetrahedra ($f = 4$, adjacent cells in chair-like orientation), cubes ($f = 6$) or octahedra ($f = 8$). For each lattice take the portal whose plane contains the midpoints of its chains, flatten the chains into that plane by the cosine of their angle to it (passage at the ideal normal angle), and let $r_m$ be the radius of the circle inscribed in the resulting polygon. The portals are a regular hexagon of edge $\tfrac{2\sqrt2}{3}\xi$, a square of edge $\xi$ and, taking the projected square and its tilt $\pi/4$ for $f = 8$ as assumptions of the model, a square of edge $\tfrac{\sqrt2}{2}\xi$, so

$$r_{m,4} = \frac{\sqrt6}{3}\,\xi \approx 0.82\,\xi, \qquad r_{m,6} = \frac12\,\xi, \qquad r_{m,8} = \frac{\sqrt2}{4}\,\xi \approx 0.35\,\xi .$$

The portals for $f = 4$ and $f = 8$ also have nonzero depth normal to the plane ($\tfrac13\xi$ and $\tfrac{\sqrt2}{2}\xi$), which the inradius ignores.

## Context

Graduate. Richbourg, Ravikumar and Peppas propose replacing the mesh size by this mesh radius in models of solute diffusivity, so that higher junction functionality, which slightly increases $\xi$ at fixed composition, would restrict transport more. The result is a statement about the specified projected portals only; it is not a maximum over passage directions or paths, it ignores chain thickness and flexibility, and the authors stress that solutes larger than $r_m$ can still pass dynamic, heterogeneous networks.

## Depends on


- [Mesh size of a swollen network](mesh-size-of-a-swollen-network.md)
- [In-plane length of a straight chain](in-plane-chain-length.md)

## Proof depends on


- [Inradius of a regular hexagon](regular-hexagon-inradius.md)
- [Inradius of a square](square-inradius.md)

## Expansion

For each specified portal, identify its cyclic boundary of chains and orthogonally project each chain onto the plane containing the chain midpoints. Shared junctions project to shared endpoints, so the projected segments form a closed walk. Show that this walk bounds a nondegenerate convex hexagon with six interior angles of $120^\circ$ for the tetrahedral chair, and a nondegenerate quadrilateral with four right angles for the cubic portal. For the octahedral portal, the projected square and the tilt $\pi/4$ of its chains are assumptions of the radius model. Whether chains with shared junctions realize this square in space is left open. At a shared corner, the two tilted unit vectors along the chains have equal normal components of size $\tfrac{\sqrt2}{2}$ and orthogonal projections, so their dot product is $\tfrac12$. If instead the chains at a junction run along the outward normals of the faces of a regular octahedron, two of them have dot product $-1$ or $\pm\tfrac13$.

The projected length of a chain tilted by $\theta$ to the plane is $\xi\cos\theta$. Derive the tilt for the tetrahedral chair from the regular tetrahedron's face–edge–face angle and show that its cosine is $\tfrac{2\sqrt{2}}{3}$. For the cubic and octahedral portals, the stated tilts of $0$ and $\pi/4$ give common side lengths $\xi$ and $\tfrac{\sqrt{2}}{2}\xi$, respectively.

Once the projected shapes and their common side lengths have been established, or assumed for $f = 8$, apply the regular-hexagon inradius lemma to obtain $\tfrac{\sqrt{3}}{2}\cdot\tfrac{2\sqrt{2}}{3}\xi=\tfrac{\sqrt{6}}{3}\xi$. Apply the square inradius lemma to obtain $\tfrac12\xi$ and $\tfrac12\cdot\tfrac{\sqrt{2}}{2}\xi=\tfrac{\sqrt{2}}{4}\xi$. Whether these portals are maximal among planar sections, and how finite fiber thickness affects passage, are separate questions.

## Sources

- N. R. Richbourg, A. Ravikumar and N. A. Peppas, "Solute Transport Dependence on 3D Geometry of Hydrogel Networks", Macromolecular Chemistry and Physics (2021), <https://doi.org/10.1002/macp.202100138>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC8389770/>: section "Mesh Radius and Solute Diffusion in a Network", Figure 4 caption and text (portal shapes, in-plane reductions, plane-normalized depths and the three mesh radii)
- N. R. Richbourg, A. Ravikumar and N. A. Peppas, Supplementary Materials for "Solute Transport Dependence on 3D Geometry of Hydrogel Networks" (public supplement), <https://hydrogeldesign.org/wp-content/uploads/2023/08/NR-Geom-SI.pdf>: pp. 1–2: choice of portal plane through chain midpoints, flattening at the ideal normal angle, in-plane mesh sizes and depths, inscribed-circle calculation
- Hydrogel Design, "Mesh Transport" (model pages, accessed November 2026), <https://hydrogeldesign.org/the-model/mesh-transport/>: the case formula for $r_m$ at $f = 4, 6, 8$
