# Fewest turns in a grid cycle cover

**Question as posed (TOPP 53).** In a planar grid graph (any finite set of integer lattice points, with every pair at distance 1 joined by an edge), what is the computational complexity of finding a cycle cover of all vertices that uses the fewest 90-degree turns, where a 180-degree reversal counts as two turns?

**Published result.** Fekete and Krupke proved NP-hardness for the minimum-turn cycle-cover problem in grid graphs.

## Depends on

- [NP-complete problems are NP-hard](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/canonical-machine-complexity/np-hard.md)

The unit grid graph, closed routes covering its vertices and the costs of quarter-turns and reversals.

## Proof depends on

The question does not assume an answer.

## Expansion

Specify how a route covers vertices and whether a vertex may be traversed more than once. Count each reversal as two right-angle turns.

## Sources

- [The Open Problems Project, problem 53](https://topp.openproblem.net/p53).
- [What Goes Around Comes Around: Covering Tours and Cycle Covers with Turn Costs](https://doi.org/10.1007/s00224-024-10178-8).
