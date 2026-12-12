# A short continuous traversal forces a satisfying assignment

Let $P_1,P_2$ be Bringmann's planar curves for a CNF formula with at least one clause, with one gadget for each assignment to each half of the variable partition. If their continuous Fréchet distance $d_F(P_1,P_2)$, with pauses allowed, is at most $1.001$, then there is a pair of partial assignments, one on each side, whose union satisfies the formula.

## Proof sketch

In Bringmann's proof the control points identify one pair of gadgets. At the first arrival at each clause vertex in either selected gadget, the other walker is close along its gadget to the vertex for that same clause. If neither assignment satisfied the clause, the distance from the first walker to the segment carrying the second would exceed $1.001$.

## Depends on

- [Satisfiability of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [The two curves encoding a CNF formula](split-assignment-curves.md)
- [Continuous Fréchet traversals with pauses](continuous-traversals.md)

## Proof depends on

- [Following the same clause through a continuous traversal](clause-synchronization.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §3.2, Lemma 3.7 and its proof.
