# Deterministic reversible gadgets are matchings

Determinism and reversibility are the two conditions on gadgets used for motion planning with unboundedly many moves. This page describes the shape of the transition graph of a gadget that satisfies both conditions at once.

A *gadget* has a finite set of *locations* and a finite set of *states*. Its *transition graph* has a vertex for each pair (state, location) and an edge from $(s, a)$ to $(s', b)$ when a robot may enter at location $a$ in state $s$, exit at location $b$, and leave the gadget in state $s'$. A gadget is *deterministic* if its transition graph has out-degree at most $1$, and *reversible* if the reverse of every edge of its transition graph is again an edge. A *matching* is an undirected graph in which no two edges share a vertex, and its *bidirectional version* is the directed graph with both directed edges $(u, v)$ and $(v, u)$ for each of its edges $\{u, v\}$.

**Lemma.** Deterministic reversible gadgets are those whose transition graph is the bidirectional version of a matching.

## Depends on

- [Gadgets and tunnel gadgets](gadgets-and-tunnel-gadgets.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 1.2 (gadget types: determinism and reversibility together are equivalent to the transition graph being the bidirectional version of a matching).
