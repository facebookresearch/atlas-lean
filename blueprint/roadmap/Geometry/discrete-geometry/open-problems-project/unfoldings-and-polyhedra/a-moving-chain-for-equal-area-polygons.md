# A moving chain for equal-area polygons

For any nonempty finite family of simple planar polygons of the same area, there is a single chain of polygonal pieces hinged at vertices that can form each polygon. More precisely, each target has a configuration in which the pieces tile its region, and the chain can move continuously between any two of these configurations in the plane without crossings or overlap of piece interiors. The pieces and their hinges are the same for every target; only their placements change.

For a family of two this answers the question in The Open Problems Project, problem 47. Producing two static assemblies would answer a weaker question: it would not show that the hinges can carry one assembly to the other through legal configurations.

## Depends on

- [Simple polygons](../../../../ComputerScience/computational-geometry-and-graphics/planar-and-combinatorial-geometry/polygons-and-triangulations/part-02/simple-polygons.md): the targets bound planar regions of equal area.
- [Pieces and hinges of a hinged figure](pieces-and-hinges-of-a-hinged-figure.md): the incidence graph of the construction is a chain.
- [Planar configurations of a hinged figure](planar-configurations-of-a-hinged-figure.md): both tilings and intermediate placements must be legal.

## Proof depends on

The static common-dissection result gives one hinged figure forming all the targets (Corollary 7). The refinement theorem subdivides that figure into a chain retaining the target configurations and admitting a continuous noncrossing motion between them (§4, Theorems 9 and 12).

## Expansion

Separate the static common-refinement construction from the motion theorem for its chain-like refinement. The latter is needed even after every target tiling has been constructed.

## Sources

- [The Open Problems Project, problem 47](https://topp.openproblem.net/p47), for the question about a pair of polygons.
- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), Theorem 1 (existence and motion), Corollary 7 and §4.
