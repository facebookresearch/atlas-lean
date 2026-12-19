# Dependence distances in a statement-wise affine transformation

Let $p\in\mathbb Z^q$ be the program parameters, ranging over the valid parameter vectors of the affine loop nest. Each statement $S$ has an iteration domain $D_S(p)\subseteq\mathbb Z^{d_S}$. An edge $e:S\to T$ in the dependence graph specifies an integer polyhedron of triples $(x,y,p)$ with source $x\in D_S(p)$ and target $y\in D_T(p)$. Write $P_e(p)$ for its pairs at $p$. The graph can have several edges between the same statements, including edges from a statement to itself. Besides flow, anti and output dependences, the graph can record input dependences between reads of the same location. The flow, anti and output edges are the **legality edges**; input edges, recorded for reuse, are not.

A **scattering** assigns each statement a list of integer affine functions with the same number of rows across statements. In row $j$ the function and the distance along $e$ are

$$
\phi_S^j(x)=a_S^j\cdot x+b_S^j,\qquad
\delta_e^j(x,y)=\phi_T^j(y)-\phi_S^j(x),
$$

where $a_S^j\in\mathbb Z^{d_S}$ and $b_S^j\in\mathbb Z$ do not depend on $p$.

- A row meets the **tiling condition** on a given set of edges if $\delta_e^j(x,y)\ge 0$ for every such edge, every valid $p$ and every $(x,y)\in P_e(p)$. For a band of consecutive rows the condition is imposed on each row, with one set of edges for the whole band: every legality edge not satisfied at a level before the band.
- An edge is **satisfied at level** $\ell$ if, throughout its polyhedron, the distances in rows $1,\ldots,\ell-1$ are nonnegative and the distance in row $\ell$ is at least one. At level one only the latter test applies.

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)
- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)

## Proof depends on

None.

## Sources

- U. Bondhugula, A. Hartono, J. Ramanujam and P. Sadayappan, [*A Practical Automatic Polyhedral Parallelizer and Locality Optimizer*](https://www.ece.lsu.edu/jxr/Publications-pdf/pldi08.pdf), PLDI 2008, author copy: §2.1, (1) and Definition 3 (PDF pp. 2–3) for the graph, transformations and satisfaction; §§3.1–3.2, (2)–(3) and the paragraph on partial tiling (PDF p. 3) for the row condition and distance; §4.1 (PDF p. 4) for input dependences, which get no legality constraint; §5.2 just before Theorem 1 (PDF p. 5) for the common row count.
