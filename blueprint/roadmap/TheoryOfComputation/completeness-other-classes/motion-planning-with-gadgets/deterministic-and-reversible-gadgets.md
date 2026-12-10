# Deterministic and reversible gadgets

Motion planning with unboundedly many moves is studied for gadgets whose traversals are forced and can be undone. This page defines these two conditions on a gadget, determinism and reversibility, in terms of its transition graph.

A *gadget* has a finite set of *locations* and a finite set of *states*. Its *transition graph* has a vertex for each pair (state, location) and an edge from $(s, a)$ to $(s', b)$ when a robot may enter at location $a$ in state $s$, exit at location $b$, and leave the gadget in state $s'$; here $s, s'$ are states and $a, b$ are locations. The *out-degree* of a vertex is the number of edges that leave it, and the *reverse* of an edge from $u$ to $v$ is the edge from $v$ to $u$.

**Definition.** A gadget is *deterministic* if its transition graph has out-degree at most $1$, and *reversible* if the reverse of every edge of its transition graph is again an edge.

## Depends on

- [Gadgets and tunnel gadgets](gadgets-and-tunnel-gadgets.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 1.2 (gadget types: deterministic and reversible gadgets).
