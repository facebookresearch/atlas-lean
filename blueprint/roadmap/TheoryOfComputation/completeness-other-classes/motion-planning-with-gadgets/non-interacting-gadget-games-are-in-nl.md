# Non-interacting gadget games are in NL

Can a single robot reach its goal in a system of tunnel gadgets when no traversal of a tunnel changes the other tunnels of its gadget? This page gives an upper bound on the complexity of this question when the number of moves is not bounded.

A *gadget* has a finite set of *locations* and a finite set of *states*; a robot may enter it at one location and exit at another, which changes its state. For a positive integer $k$, a *$k$-tunnel* gadget has $2k$ locations paired by a perfect matching into *tunnels*, and each state only says in which direction(s) each tunnel can be traversed. A gadget has *interacting tunnels* if traversing some tunnel changes the traversability of another tunnel of the same gadget.

A *system of gadgets* consists of gadgets, their initial states and a *connection graph* on their locations; a robot moves freely along the connection graph and changes position otherwise only by traversing a gadget according to its current state, each traversal counting as one move. In the *one-player game* one asks whether a robot can reach a goal location from its start location. NL is the class of problems decidable by a nondeterministic algorithm in logarithmic space.

**Theorem.** With unboundedly many moves, $k$-tunnel gadgets without interacting tunnels make the one-player game solvable in NL.

## Depends on

- [Gadgets and tunnel gadgets](gadgets-and-tunnel-gadgets.md)
- [Systems of gadgets and motion-planning games](systems-of-gadgets-and-motion-planning-games.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 2 (1-Player Unbounded Motion Planning), the theorem that 1-player motion planning with non-interacting-$k$-tunnel gadgets is in NL.
