# Hearn–Demaine: nondeterministic constraint logic

Deciding whether a given edge of an And/Or constraint graph can eventually be reversed by legal edge reversals, nondeterministic constraint logic, is PSPACE-complete even for planar graphs; it yields PSPACE-hardness of sliding-block puzzles with dominoes and PSPACE-completeness of Rush Hour.

**Theorem (Hearn and Demaine, 2005).** A *constraint graph* is an undirected graph, in which loops and multiple edges are allowed, with a nonnegative integer weight on each edge and an integer minimum in-flow constraint at each vertex. A *configuration* is an orientation of all edges such that, at every vertex, the total weight of the edges directed into it is at least its constraint; a *move* reverses one edge so that the result is again a configuration. An *And vertex* has constraint $2$ and three incident edges of weights $1$, $1$ and $2$; an *Or vertex* has constraint $2$ and three incident edges of weight $2$; an *And/Or constraint graph* has only such vertices. The problem *configuration-to-edge* asks, given a constraint graph, a configuration and an edge, whether some sequence of moves reverses that edge. Then:

- configuration-to-edge is $\mathrm{PSPACE}$-complete, even for And/Or constraint graphs, and so are the variants *configuration-to-configuration* (is a second given configuration reachable?) and *edge-to-edge*;
- these problems remain $\mathrm{PSPACE}$-complete for planar And/Or constraint graphs, and for planar And/Or graphs whose Or vertices are all protected (two of the edges of each Or vertex can never both point inward);
- every And/Or constraint graph has an equivalent simple, planar, $3$-connected And/Or graph computable in polynomial time.

As applications: the *Sliding Blocks* problem, given rectangular blocks of constant integral sizes in a rectangular box, can the blocks be translated and rotated without overlap so as to move a particular block, is $\mathrm{PSPACE}$-hard even when every block is a $1 \times 2$ domino; *Rush Hour*, a sliding-block configuration on a grid in which each block slides only along its length and the goal is to move a particular block to a particular location at the edge of the grid, is $\mathrm{PSPACE}$-complete with blocks of sizes $1 \times 2$ and $1 \times 3$; and *Sokoban* is $\mathrm{PSPACE}$-complete even without barriers.

## Expansion

Membership: a configuration is described by one bit per edge, and the legal moves from it are computable in polynomial time, so reachability can be decided in nondeterministic polynomial space, hence in $\mathrm{PSPACE}$ by Savitch's theorem; the same argument applies to Rush Hour and Sokoban. For Sliding Blocks the source notes membership when moves are restricted to unit translations. Hardness of configuration-to-edge reduces quantified Boolean formulas in conjunctive normal form: a chain of quantifier gadgets, one per quantifier, feeds variable assignments into a network of And and Or vertices for the formula, whose output returns to the last quantifier gadget; the satisfied-out edge of the first quantifier gadget can be reversed exactly when the formula is true. A crossover gadget built from And and Or vertices removes edge crossings, protected-Or subgraphs replace Or vertices, and spur gadgets remove loops and multiple edges and enforce $3$-connectivity. The puzzle reductions tile the board with block gadgets that behave like And and protected Or vertices and route signals along planar wires.

Key unstated prerequisites needed before this node is ready for formalization:

- Constraint graphs as multigraphs with loops, weights and in-flow constraints, with configurations, moves and the three decision problems.
- Savitch's theorem and the $\mathrm{PSPACE}$-completeness of quantified Boolean formulas in conjunctive normal form.
- The quantifier, crossover, protected-Or and spur gadgets with their constraint-preservation lemmas.
- Precise geometric models of Sliding Blocks, Rush Hour and Sokoban, and the correctness of their vertex gadgets.

## Depends on

- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Proof depends on

- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Sources

- Robert A. Hearn and Erik D. Demaine, "PSPACE-completeness of sliding-block puzzles and other problems through the nondeterministic constraint logic model of computation", *Theoretical Computer Science* 343(1–2), 2005, 72–96, [https://doi.org/10.1016/j.tcs.2005.05.008](https://doi.org/10.1016/j.tcs.2005.05.008) (main theorems).
- Robert A. Hearn and Erik D. Demaine, "PSPACE-completeness of sliding-block puzzles and other problems through the nondeterministic constraint logic model of computation", [arXiv:cs/0205005v5](https://arxiv.org/abs/cs/0205005v5) (Section 2 for the model and And/Or graphs, with loops and multiple edges allowed; Theorem 5 and Corollary 6; Theorem 9 for planar graphs; Theorem 11 for protected Or vertices; Theorem 12 for simple planar $3$-connected graphs; Theorem 15 for Sliding Blocks; Theorem 19 for Rush Hour; Theorem 22 for Sokoban; numbering may differ in the journal version).
