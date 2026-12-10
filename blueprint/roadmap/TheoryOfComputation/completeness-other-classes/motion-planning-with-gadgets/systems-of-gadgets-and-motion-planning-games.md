# Systems of gadgets and motion-planning games

Gadgets joined by a connection graph form a board on which robots move. This page defines systems of gadgets and the one-player, two-player and team motion-planning games played on them, together with the question each game asks.

A *gadget* has a finite set of *locations* and a finite set of *states*. Its *transition graph* has an edge from $(s, a)$ to $(s', b)$ when a robot may enter at location $a$ in state $s$, exit at location $b$, and leave the gadget in state $s'$; such a move is a *traversal* of the gadget.

**Definition.** A *system of gadgets* consists of gadgets, their initial states and a *connection graph* on their locations; a robot moves freely along the connection graph and changes position otherwise only by traversing a gadget according to its current state, each traversal counting as one move. Gadgets are local: a traversal changes only the state of the traversed gadget. In the *one-player game* one asks whether a robot can reach a goal location from its start location. In the *two-player game* two players alternately move their own robots, with complete information, and one asks whether the first player has a forced win, reaching its goal before the opponent does. In a *team game* there are more than two robots, each moved by its own player, and the players are partitioned into two teams, White and Black. The players move one at a time, in a fixed cyclic order of all players given with the instance, and a team wins when one of its robots reaches its goal. After the start each player sees only the states of the gadgets its robot can reach through the connection graph, and one asks whether the White team has a forced win.

## Depends on

- [Gadgets and tunnel gadgets](gadgets-and-tunnel-gadgets.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 1.1 (systems of gadgets, the connection graph, locality of gadgets, and the one-player, two-player and team games).
