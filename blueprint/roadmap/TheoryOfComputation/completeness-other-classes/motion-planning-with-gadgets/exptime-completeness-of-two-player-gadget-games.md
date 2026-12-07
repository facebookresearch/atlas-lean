# EXPTIME-completeness of two-player gadget games

Two players race their robots through a system of gadgets, with no bound on the number of moves. This page gives the complexity of deciding whether the first player has a forced win, for reversible deterministic tunnel gadgets in which traversing one tunnel can change another.

A *gadget* has a finite set of *locations* and a finite set of *states*. Its *transition graph* has a vertex for each pair (state, location) and an edge from $(s, a)$ to $(s', b)$ when a robot may enter at location $a$ in state $s$, exit at location $b$, and leave the gadget in state $s'$. For a positive integer $k$, a *$k$-tunnel* gadget has $2k$ locations paired by a perfect matching into *tunnels*, and each state only says in which direction(s) each tunnel can be traversed. A gadget is *deterministic* if its transition graph has out-degree at most $1$, and *reversible* if the reverse of every edge of its transition graph is again an edge. A gadget has *interacting tunnels* if traversing some tunnel changes the traversability of another tunnel of the same gadget.

A *system of gadgets* consists of gadgets, their initial states and a *connection graph* on their locations; a robot moves freely along the connection graph and changes position otherwise only by traversing a gadget according to its current state, each traversal counting as one move. In the *two-player game* two players alternately move their own robots, with complete information, and one asks whether the first player has a forced win, reaching its goal before the opponent does. The two-player game with a gadget is played on systems built from copies of that gadget. EXPTIME is the class of problems decidable in exponential time, and a problem is EXPTIME-complete if it is in EXPTIME and every problem in EXPTIME reduces to it in polynomial time.

**Theorem.** With unboundedly many moves, any interacting-tunnel reversible deterministic $k$-tunnel gadget makes two-player games EXPTIME-complete.

## Depends on

- [Gadgets and tunnel gadgets](gadgets-and-tunnel-gadgets.md)
- [Systems of gadgets and motion-planning games](systems-of-gadgets-and-motion-planning-games.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 3 (2-Player Unbounded Motion Planning), the theorem that 2-player motion planning with any interacting-$k$-tunnel reversible deterministic gadget is EXPTIME-complete.
