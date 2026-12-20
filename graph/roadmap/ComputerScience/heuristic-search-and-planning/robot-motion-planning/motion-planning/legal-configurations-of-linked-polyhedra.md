# Legal configurations of linked polyhedra

In $\mathbb R^3$ let $O$ be the union of a finite list of fixed obstacles. A robot has
$m \ge 1$ rigid bodies $P_1,\ldots,P_m$. Each obstacle and each body is given as a finite
union of convex pieces. A piece is the solution set of a finite system $Ax \le b$ with
rational entries, where $A$ has three columns. The inequalities are weak: the boundary
belongs to the piece. The obstacle list may be empty. An empty union denotes the
empty set and a system with no rows describes all of $\mathbb R^3$.

A spherical joint identifies a marked vertex, a vertex of one of the body's convex
pieces, on each of the bodies incident to it. A placement tuple $q$ assigns to each
body a map $T_i(x)=R_i x+t_i$ with $R_i \in \mathrm{SO}(3)$ a rotation and
$t_i \in \mathbb R^3$ a translation vector. Use the subspace topology from the
product of the real matrix and vector coordinate spaces.

For the obstacle test alone, take the occupied set to be
$A(q)=\bigcup_{i=1}^m T_i(P_i)$. The obstacle-free space is the set of tuples
with $A(q)\cap O=\varnothing$. This test imposes no joint or body–body constraints.

The **legal configuration space** $C_{\mathrm{legal}}$ consists of the obstacle-free
tuples that also satisfy both of the following conditions:

- At each joint the marked vertices have the same image. The joint imposes no
  further restriction on relative rotation.
- For $i\ne j$, every point of $T_i(P_i)\cap T_j(P_j)$ is the image of a joint shared
  by those two bodies. In particular, even touching is forbidden away from such joints.
  Requiring the joint to be shared by the two bodies in contact is a convention
  chosen here. It is one reading of Reif's rule, which forbids a body to meet another
  body except at its own linkage vertices.

## Depends on

- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)
- [Rational polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-rational-polyhedron.md)
- [Homogeneous transformation matrices represent rigid motions](../../../../Physics/classical-mechanics/robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Configuration-space obstacle region](../configuration-spaces-for-motion-planning/c-obs.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)

## Proof depends on

None.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§3.1.1, (3.7)–(3.9)](https://lavalle.pl/planning/node82.html) for the pieces,
  [§4.2.2, (4.31)](https://lavalle.pl/planning/node154.html) and
  [§4.2.3](https://lavalle.pl/planning/node155.html) for placements and joint freedom,
  [§4.3.1, (4.34)–(4.35)](https://lavalle.pl/planning/node158.html) for obstacle contact,
  and [§6.5.1, first paragraph on motion planning lower bounds](https://lavalle.pl/planning/node303.html)
  for rational polyhedra and spherical joints.
- J. H. Reif, [*Complexity of the Generalized Mover's Problem*](https://users.cs.duke.edu/~reif/paper/movers.pdf),
  author's preprint of chapter 11 of *Planning, Geometry and Complexity of Robot Motion*
  (1987), §2.1, p. 273, for the linkage convention and the contact rule, read as in the second
  condition above. For a
  formulation in terms of collision pairs see LaValle,
  [§4.3.1, (4.36)](https://lavalle.pl/planning/node159.html).
