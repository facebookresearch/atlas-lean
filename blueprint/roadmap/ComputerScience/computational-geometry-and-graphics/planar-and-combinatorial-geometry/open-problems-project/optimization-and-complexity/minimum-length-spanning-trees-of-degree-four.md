# Minimum-length spanning trees of degree four

**Question as posed (TOPP 48).** Given a finite point set in the Euclidean plane, what is the computational complexity of finding a spanning tree in which every vertex has degree at most 4 and whose total Euclidean edge length is as small as possible? In particular, is this NP-hard, as Papadimitriou and Vazirani conjectured?

**Published result.** Francke and Hoffmann proved NP-hardness for the planar degree-four problem.

Related Atlas material: [Minimum spanning tree of a vertex list](../../../../algorithm-design-and-optimization/approximation-algorithms/double-tree-approximation-for-metric-tsp/is-min-spanning.md).

## Depends on

- [Polynomial-time many-one reduction](../../../../../TheoryOfComputation/structural-complexity/cook-levin-and-np-theory/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [The complexity class NP](../../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/np.md)
- [Spanning tree within an edge set](../../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/is-spanning-tree-in.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Fix the degree cap at four and optimize total Euclidean length.

## Sources

- [The Open Problems Project, problem 48](https://topp.openproblem.net/p48).
- [The Euclidean degree-4 minimum spanning tree problem is NP-hard](https://doi.org/10.1145/1542362.1542399).
