# The generalized mover's decision problem

An instance specifies fixed polyhedral obstacles in $\mathbb R^3$, a robot of finitely
many polyhedra linked freely at spherical joints, and two legal configurations $q_I$
and $q_G$ of the whole robot. The number of bodies is part of the input. Use one
connected assembly: any two bodies are linked by a sequence of joints. A single
body needs no joint. The two input placements have rational matrix and translation
entries in the convention below.

Let $C_{\mathrm{legal}}$ be the legal configuration space of the assembly.
The answer is yes exactly when there is a continuous path
$q:[0,1]\to C_{\mathrm{legal}}$ with $q(0)=q_I$ and $q(1)=q_G$. At every point of
the path the robot must avoid the obstacles, maintain all joint equalities and
satisfy the contact rule between bodies. The bodies may move simultaneously. The endpoints
need not differ, and the path is not restricted to rational configurations.

**Input convention.** Use the rational semi-algebraic descriptions of the bodies and
obstacles themselves, not an expanded formula for all forbidden configurations as in
[Semi-algebraic motion planning instances and input size](semi-algebraic-motion-planning-instances-and-input-size.md).
The input size is the bit length of the following record. To fix the binary syntax
left open by the geometric description, use these conventions:

- In order, record the obstacle list, body list, joint list and the two placements
  of the robot (initial, then goal). A polyhedron is a list of pieces, each a list
  of rows $(a,b,c,d)$ for $ax+by+cz\le d$.
- A joint lists the distinct incident body indices (starting at $1$) paired with
  their marked vertex coordinates in the respective body frames. Each joint involves
  at least two bodies. Each placement lists, in body order, the rotation matrix
  (row by row) and translation vector for each body.
- Prefix every list with its length. Use the linked prefix-free code of a natural
  number for lengths, indices and magnitudes. All geometric data are rational.
  Encode a rational by a sign bit ($1$ for negative), numerator magnitude and
  positive denominator, without requiring lowest terms. Concatenate
  fields in the stated order. Reject any string that is not exactly one valid record,
  including one with an illegal endpoint.

## Depends on

- [Legal configurations of linked polyhedra](legal-configurations-of-linked-polyhedra.md)
- [Path Problem](../configuration-spaces-for-motion-planning/path-problem.md)
- [Solvable path problem](../configuration-spaces-for-motion-planning/solvable.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Prefix-free code of a natural number](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/encode-nat-prefix.md)

## Proof depends on

None.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§4.3.1, Formulation 4.1](https://lavalle.pl/planning/node160.html) for the path query,
  [§3.1.2](https://lavalle.pl/planning/node83.html) for the semi-algebraic model and
  [§6.5.1, paragraphs 1 and 3 on motion planning lower bounds](https://lavalle.pl/planning/node303.html)
  for the polyhedral restriction and the role of the encoding.
- J. H. Reif, [*Complexity of the Generalized Mover's Problem*](https://users.cs.duke.edu/~reif/paper/movers.pdf),
  author's preprint of chapter 11 of *Planning, Geometry and Complexity of Robot Motion*
  (1987), §2.1, p. 273, for the binary record of polyhedra, joints and rational
  endpoint positions, its length and the decision question. The connected assembly
  convention follows the linked robot in §2.4, Figure 6, p. 276. The field codes and
  the choice of matrix entries for rational placements are conventions here.
