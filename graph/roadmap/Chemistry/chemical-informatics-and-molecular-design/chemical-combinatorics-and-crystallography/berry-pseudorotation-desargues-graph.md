# Berry Pseudorotation Graph Is the Desargues Graph

For a trigonal bipyramidal center with five distinct ligands, the 20 stereoisomers connected by Berry pseudorotations form the Desargues graph, and identifying enantiomers gives the Petersen graph.

Label the ligands $1,\dots,5$. A configuration places them at the two axial and three equatorial sites of a trigonal bipyramid; configurations related by a proper rotation of the bipyramid (its rotation group $D_3$, of order 6) are the same stereoisomer, so there are $5!/6=20$ stereoisomers, and the mirror image of a stereoisomer is its enantiomer. A Berry pseudorotation with pivot an equatorial ligand $p$ moves the two axial ligands to equatorial sites and the two equatorial ligands other than $p$ to axial sites, keeping $p$ equatorial. Let $\mathcal{B}$ be the graph whose vertices are the 20 stereoisomers, two being adjacent when one is obtained from the other by a single Berry pseudorotation. The Desargues graph is the graph on the 2-element and 3-element subsets of $\{1,\dots,5\}$ with a 2-subset adjacent to a 3-subset exactly when it is contained in it; the Petersen graph is the graph on 2-element subsets of $\{1,\dots,5\}$ with adjacency given by disjointness.

**Theorem.** $\mathcal{B}$ is a connected cubic bipartite graph isomorphic to the Desargues graph. The enantiomer map is a fixed-point-free automorphism of $\mathcal{B}$ exchanging its two colour classes, and the quotient of $\mathcal{B}$ by it, whose vertices are the axial pairs, is isomorphic to the Petersen graph.

## Context

Topological representations of intramolecular rearrangements by reaction graphs were pioneered by Balaban and coworkers for 1,2-shifts in carbonium ions; the Desargues and Petersen graphs became the standard description of the stereochemical nonrigidity of five-coordinate phosphorus compounds.

## Depends on

None.

## Proof depends on

None.

## Expansion

A stereoisomer is a coset of $D_3$ in the symmetric group on the five sites, and since $D_3$ consists of even permutations, the parity of a configuration relative to a reference is well defined; a reflection is a transposition, so enantiomers have opposite parity, and each axial pair carries exactly two stereoisomers, one of each parity. A direct coordinate computation shows a Berry pseudorotation realizes a 4-cycle of ligands, an odd permutation, so it reverses parity, and it replaces the axial pair by the pair of non-pivot equatorial ligands, which is disjoint from it. Hence $\mathcal{B}$ is the bipartite double cover of the Petersen graph, each of the three disjoint pairs being reached once; this double cover is the Desargues graph via the bijection sending a stereoisomer of one parity to its axial pair and one of the other parity to the complement of its axial pair. Key sub-lemmas are the parity invariance under $D_3$, the explicit pseudorotation permutation, and the identification of the bipartite double cover of the Petersen graph with the Desargues graph.

## Sources

- [A. T. Balaban, D. Farcasiu, R. Banica, Graphs of multiple 1,2-shifts in carbonium ions and related systems, Revue Roumaine de Chimie 11 (1966) 1205-1227](https://revroum.lew.ro/)
- [P. C. Lauterbur, F. Ramirez, Pseudorotation in trigonal-bipyramidal molecules, Journal of the American Chemical Society 90 (1968) 6722-6726](https://doi.org/10.1021/ja01026a029)
