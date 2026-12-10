# The topological thrackle conjecture reduces to two even cycles meeting at one vertex

For the topological thrackle convention, Fulek and Pach (§2, the last paragraphs with Figure 4, recalling an observation of Woodall; Lemma 5 gives the doubling step) reduced the conjecture that every thrackle has at most as many edges as vertices to the following assertion: no graph consisting of two even cycles sharing exactly one vertex admits a thrackle drawing. The graph in this assertion contains exactly the vertices and edges of the two cycles.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md), including the requirement of exactly one meeting for every pair of edges.

## Proof depends on

Two cycles with just one common vertex already have one more edge than vertex, giving one implication by counting. For the converse, Woodall’s reduction starts with a connected counterexample with one more edge than vertex and with its leaves removed. It doubles a connecting or shared path when necessary to obtain two cycles with just one common vertex. Conway’s odd-cycle doubling and another application of the path step if necessary give two even cycles with just one common vertex. These operations construct new thrackle drawings; the target pair of even cycles need not be a subgraph of the original counterexample.

## Expansion

The [roadmap](README.md) separates the abstract graph reduction from the drawing operations. Spell out the path step for the joined and shared-path cases in Fulek–Pach §2, Figure 4. In the cycle step retain the local order of incident arcs used in Lemma 5. Neither step may weaken the crossing condition from exactly once to parity.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway’s Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, paragraph following the conjecture.
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture*](https://doi.org/10.1016/j.comgeo.2011.02.001), *Computational Geometry* 44 (2011), 345–355, §2; [proceedings edition](https://doi.org/10.1007/978-3-642-18469-7_21), [author copy](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), §2, Lemma 5 and the last paragraphs with Figure 4.
