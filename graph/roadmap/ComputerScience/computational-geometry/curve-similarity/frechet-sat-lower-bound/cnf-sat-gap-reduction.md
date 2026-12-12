# The CNF-SAT gap reduction to Fréchet distance

Let $\varphi$ be a CNF formula on $N\ge1$ variables with $M\ge1$ clauses of unrestricted width. Each clause is given by two sets of variable indices, one for positive literals and one for negative literals, so each signed literal occurs at most once per clause. One can construct two planar polygonal curves in time $O(NM2^{N/2})$, each with $O(M2^{N/2})$ vertices. The **same pair** $P_1,P_2$ has the following gap for either choice of distance $D$: continuous Fréchet distance with pauses, or discrete Fréchet distance allowing simultaneous steps.

- If $\varphi$ is satisfiable, then $D(P_1,P_2)\le1$.
- If $\varphi$ is unsatisfiable, then $D(P_1,P_2)>1.001$.

## Proof sketch

Bringmann lists the assignments to each of two nearly equal halves of the variables. Each assignment contributes one gadget with one vertex per clause and a constant number of additional vertices.

For the discrete distance, a traversal of width at most $1.001$ selects two gadgets whose assignments jointly satisfy every clause (Lemma 3.4). Conversely, a satisfying assignment gives a discrete traversal of width at most $1$ (Lemma 3.5).

For the continuous distance, Lemma 3.7 shows that even a continuous traversal of width at most $1.001$ forces a satisfying assignment. In the satisfiable case the width-one discrete upper bound also bounds the continuous distance, since continuous distance is no larger than discrete distance (Lemma 3.9).

## Depends on

- [Satisfiability of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [Continuous Fréchet traversals with pauses](continuous-traversals.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)

## Proof depends on

- [The two curves encoding a CNF formula](split-assignment-curves.md)
- [A short discrete traversal forces a satisfying assignment](discrete-soundness.md)
- [A satisfying assignment gives a width-one discrete traversal](satisfying-traversal.md)
- [A short continuous traversal forces a satisfying assignment](continuous-soundness.md)
- [Continuous Fréchet distance is at most discrete Fréchet distance](continuous-at-most-discrete.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §2, “Satisfiability” (clause representation); §3.1, Lemmas 3.4–3.5 and “Proof of Theorem 1.1, discrete case” (gap, size and construction time); §3.2, Lemmas 3.7 and 3.9 (continuous gap); §3.3 (rounded variable splits).
