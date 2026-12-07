# The locking 2-toggle

The locking 2-toggle is a small concrete tunnel gadget that serves as a base gadget for hardness of motion planning. This page defines it.

A *gadget* has a finite set of *locations* and a finite set of *states*, and a robot that traverses it, entering at one location and exiting at another, changes its state. A *$2$-tunnel* gadget has $4$ locations paired by a perfect matching into two *tunnels*, and each state only says in which direction(s) each tunnel can be traversed. A traversal *blocks* a tunnel when afterwards that tunnel cannot be traversed in either direction, and a traversal is *reversed* by traversing the same tunnel in the opposite direction.

**Definition.** The *locking 2-toggle* is the $2$-tunnel gadget with three states: in one state either tunnel can be traversed in one direction, and such a traversal blocks the other tunnel until it is reversed.

## Depends on

- [Gadgets and tunnel gadgets](gadgets-and-tunnel-gadgets.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 1.3 (the locking 2-toggle and its figure among the basic gadgets).
