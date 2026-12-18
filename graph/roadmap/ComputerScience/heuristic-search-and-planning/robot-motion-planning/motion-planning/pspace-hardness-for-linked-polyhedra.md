# PSPACE-hardness of motion planning for linked polyhedra

LaValle reports PSPACE-hardness for motion planning in $\mathbb R^3$ among fixed
polyhedral obstacles, with a finite but unbounded number of polyhedral bodies
joined by spherical joints and rational coordinates for the polyhedra. The
simulation uses the motion of linked parts through tunnels to represent the steps
of a symmetric Turing machine.

This is a bound for the model described in LaValle, §6.5.1. It is not a claim of
hardness for the specific binary record in
[The generalized mover's decision problem](generalized-mover-decision-problem.md).
For the separate upper-bound question, see
[PSPACE membership and roadmap complexity of algebraic motion planning](pspace-membership-and-roadmap-complexity-of-algebraic-motion.md).

## Expansion

For the exact binary encoding, a suitable expansion would give the following reduction:

- For each decision problem in PSPACE, construct a polynomial-time map from input
  words to valid records of polynomial bit length, including rational half-space data,
  joint vertices and legal initial and goal placements with rational rotation matrices
  and translation vectors.
- Prove both directions: acceptance gives a legal path to the specified goal, and
  every legal path to that goal implies acceptance. Reaching some placement that
  encodes the accepting state is not the specified path query.
- If following Reif's simulation, justify the symmetric machine model (§2.3,
  Proposition 3) and account for motions in both directions through the tunnels.
  See [Reverse of a path](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/inverse-path.md)
  and, for Reif's reduction convention in §2.3,
  [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md).
- Give a rational polyhedral realization of the arms and tunnels if using that
  construction. Account for the equilateral bases specified by side length
  (§2.4, pp. 275–276, Figure 5) and the semidisks in the tunnel cross-section
  (§2.4, p. 278). Any replacement geometry must preserve both directions above.

## Depends on

- [The generalized mover's decision problem](generalized-mover-decision-problem.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§6.5.1, hardness and completeness](https://lavalle.pl/planning/node302.html)
  and [§6.5.1, first and third paragraphs on motion planning lower bounds](https://lavalle.pl/planning/node303.html),
  for the reported lower bound, the simulation and the role of the encoding. The attribution there,
  [reference 817](https://lavalle.pl/planning/node858.html#Rei79), is to J. H. Reif,
  *Complexity of the Mover's Problem and Generalizations*, FOCS 1979, pp. 421–427 (not read; unverified).
- J. H. Reif, [*Complexity of the Mover's Problem and Generalizations*](https://users.cs.duke.edu/~reif/paper/FOCSmovers.pdf),
  author's extended abstract, §1, pp. 1–2, for the distinct fixed-accuracy formulation.
- J. H. Reif, [*Complexity of the Generalized Mover's Problem*](https://users.cs.duke.edu/~reif/paper/movers.pdf),
  author's preprint of chapter 11 of *Planning, Geometry and Complexity of Robot Motion*
  (1987), §2.1, p. 273, for the input model, §2.3, p. 275, for symmetric machines,
  and §2.4, pp. 275–278 and 280–281, for the geometry and simulation argument.
