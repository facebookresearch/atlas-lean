# The CNF-SAT gap reduction to Fréchet distance

Given a CNF formula $\varphi$ on $N\ge1$ variables with $M\ge1$ clauses of unrestricted width, one can construct two planar polygonal curves in time $O(NM2^{N/2})$, each with $O(M2^{N/2})$ vertices. The **same pair** $P_1,P_2$ has the following gap for either choice of distance $D$: continuous Fréchet distance with pauses, or discrete Fréchet distance allowing simultaneous steps.

- If $\varphi$ is satisfiable, then $D(P_1,P_2)\le1$.
- If $\varphi$ is unsatisfiable, then $D(P_1,P_2)>1.001$.

## Proof sketch

Bringmann lists the assignments to each of two nearly equal halves of the variables. Each assignment contributes one gadget with one vertex per clause and a constant number of additional vertices. A satisfying assignment gives the discrete upper bound. Conversely, even a continuous traversal of width at most $1.001$ forces a satisfying assignment. Continuous distance is no larger than discrete distance, so these two directions give the gap for both distances.

## Depends on

- [Satisfiability of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [Continuous Fréchet traversals with pauses](continuous-traversals.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)

## Proof depends on

- [The two curves encoding a CNF formula](split-assignment-curves.md)
- [A satisfying assignment gives a width-one discrete traversal](satisfying-traversal.md)
- [A short continuous traversal forces a satisfying assignment](continuous-soundness.md)
- [Continuous Fréchet distance is at most discrete Fréchet distance](continuous-at-most-discrete.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §3.1, Lemmas 3.4–3.5 and “Proof of Theorem 1.1, discrete case” (gap, size and construction time); §3.2, Lemmas 3.7 and 3.9 (continuous gap); §3.3 (rounded variable splits).
