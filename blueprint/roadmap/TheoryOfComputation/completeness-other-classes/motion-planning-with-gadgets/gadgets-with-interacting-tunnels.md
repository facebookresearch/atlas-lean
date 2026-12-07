# Gadgets with interacting tunnels

For one-player motion planning, the key property of a tunnel gadget is whether its tunnels affect one another. This page defines gadgets with interacting tunnels.

A *gadget* has a finite set of *locations* and a finite set of *states*, and a robot that traverses it, entering at one location and exiting at another, changes its state. For a positive integer $k$, a *$k$-tunnel* gadget has $2k$ locations paired by a perfect matching into *tunnels*, and each state only says in which direction(s) each tunnel can be traversed. The *traversability* of a tunnel in a state is the set of directions in which that tunnel can be traversed in that state.

**Definition.** A gadget has *interacting tunnels* if traversing some tunnel changes the traversability of another tunnel of the same gadget.

## Depends on

- [Gadgets and tunnel gadgets](gadgets-and-tunnel-gadgets.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 1.3 (interacting tunnels).
