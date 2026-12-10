# Gadgets and tunnel gadgets

A gadget is a finite-state device with locations that a robot can traverse between, each traversal changing its state. This page defines gadgets, their transition graphs, and $k$-tunnel gadgets, whose locations are paired into tunnels.

Throughout, $k$ is a positive integer, $s, s'$ denote states and $a, b$ denote locations.

**Definition.** A *gadget* has a finite set of *locations* and a finite set of *states*. Its *transition graph* has a vertex for each pair (state, location) and an edge from $(s, a)$ to $(s', b)$ when a robot may enter at location $a$ in state $s$, exit at location $b$, and leave the gadget in state $s'$. A *$k$-tunnel* gadget has $2k$ locations paired by a perfect matching into *tunnels*, and each state only says in which direction(s) each tunnel can be traversed.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Sections 1.1 and 1.2 (the gadget model, the transition graph and $k$-tunnel gadgets).
