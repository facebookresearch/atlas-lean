# A short discrete traversal forces a satisfying assignment

Let $P_1,P_2$ be Bringmann's planar curves for a CNF formula with at least one clause. They list all assignments to two complementary sets of variables. If $d_{dF}(P_1,P_2)\le1.001$, where a discrete traversal may advance on either or both curves at each step, then there is a pair of assignments, one to each set of variables, whose union satisfies the formula.

## Proof sketch

By Bringmann's vertex-pair classification, every pair visited by such a traversal is already within distance $1$. When the second walker visits $s_2^*$, the first must be at the start control $s_1$ of some block. When the first reaches the assignment start $r_1$ of that block, the second has passed $s_2$ but cannot have passed $t_2^*$: neither $s_1$ nor $r_1$ can be paired with $t_2^*$. Thus the second is at the assignment start $r_2$ of some gadget.

From these two starts, advancing just one walker would pair a start with a clause vertex, or pair clause vertices of opposite parity. The two walkers must therefore reach each successive clause vertex together. A matched pair lies within distance $1$ only if at least one of its two partial assignments satisfies that clause. This gives one pair of assignments satisfying all the clauses, regardless of what follows the two gadgets.

## Depends on

- [Satisfiability of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [The two curves encoding a CNF formula](split-assignment-curves.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)

## Proof depends on

- [Vertex pairs at distance at most one in the SAT curves](unit-vertex-pairs.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §3.1, Lemma 3.4 (discrete soundness), using Lemmas 3.2 (lockstep through the selected gadgets, even with suffixes) and 3.3 (admissible pairs of vertices).
