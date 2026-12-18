# PSPACE-hardness of motion planning for linked polyhedra

The generalized mover's decision problem is PSPACE-hard. For every decision problem
$L$ in PSPACE there is a polynomial-time many-one reduction to the path-existence
question for a robot with spherical joints among fixed polyhedral obstacles in
$\mathbb R^3$. Thus a binary input $w$ is a yes-instance of $L$ if and only if the
robot in the resulting instance can reach its goal from its initial configuration.

The bound uses the rational polyhedral input fixed by that decision problem. The
workspace has dimension three, but the number of bodies and the dimension of the
configuration space have no fixed upper bound. For the separate upper-bound question,
see [PSPACE membership and roadmap complexity of algebraic motion planning](pspace-membership-and-roadmap-complexity-of-algebraic-motion.md).

## Depends on

- [The generalized mover's decision problem](generalized-mover-decision-problem.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)
- [Reverse of a path](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/inverse-path.md)

## Expansion

Reif's proof uses a symmetric Turing machine: a legal motion through a tunnel can
also be traversed backwards. The missing proof prerequisites are:

- The characterization of PSPACE by symmetric machines with a polynomial space
  bound (Reif, §2.3, Proposition 3).
- The tunnel simulation (§2.4): construct the linked bodies, obstacles and rational
  query in logarithmic space, and establish both directions of the correspondence
  between machine reachability and legal motion, including reachability of the
  specified final placement. Account for the binary conventions of the decision
  problem in the construction.
- The polynomial time bound for the deterministic log-space reduction (§2.3).

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§6.5.1, hardness and completeness](https://lavalle.pl/planning/node302.html)
  and [§6.5.1, first paragraph on motion planning lower bounds](https://lavalle.pl/planning/node303.html),
  for the lower bound, its restrictions and the simulation. The attribution there,
  [reference 817](https://lavalle.pl/planning/node858.html#Rei79), is to J. H. Reif,
  *Complexity of the Mover's Problem and Generalizations*, FOCS 1979, pp. 421–427 (not read; unverified).
- J. H. Reif, [*Complexity of the Mover's Problem and Generalizations*](https://users.cs.duke.edu/~reif/paper/FOCSmovers.pdf),
  author's extended abstract, §1, pp. 1–2, for the original announcement. Its
  fixed-accuracy formulation is not the input convention used here.
- J. H. Reif, [*Complexity of the Generalized Mover's Problem*](https://users.cs.duke.edu/~reif/paper/movers.pdf),
  author's preprint of chapter 11 of *Planning, Geometry and Complexity of Robot Motion*
  (1987), §2.1, p. 273, §§2.3–2.4, p. 275 and the construction and lemma on
  pp. 280–281, for the reduction and proof prerequisites.
