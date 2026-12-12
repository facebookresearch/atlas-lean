# Finitely many instances within the distance of a fix

Let $D$ be a finite database satisfying its key constraints, with fixable integer attributes, and let $D_0$ be a fix of $D$. Put $\rho=\Delta(D,D_0)$, where $\Delta$ is the unit-weight square distance. Among instances with the same schema, keys and rigid values as $D$, only finitely many lie at square distance at most $\rho$ from $D$.

## Proof sketch

In the proof of Proposition 1, Bertossi, Bravo, Franconi and Lopatenko observe that the absolute values of all the fixable entries within this distance are bounded in terms of $\rho$ and the fixable values in $D$. The [integer interval for each position is finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Interval.lean#L99 "Int.card_Icc"), and the [product of finite sets over finitely many positions is finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Pi.lean#L199 "Set.Finite.pi"). Thus there are only finitely many instances within the given distance.

## Depends on

- [Fixes, rigid values and square distance](../least-squares-fixes-of-numerical-databases.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

The finite integer intervals and the finiteness of their finite product are linked in the proof sketch.

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), Definitions 1–2 and Proposition 1; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, proof of Proposition 1.
- The same authors, [*The complexity and approximation of fixing numerical attributes in databases under integrity constraints*](https://doi.org/10.1016/j.is.2008.01.005), *Information Systems* (2008), §3, proof of Proposition 1; [authors’ text](https://www.scs.carleton.ca/~bertossi/papers/longIS07.pdf), pp. 11–12, for the bound on the fixable entries and finiteness within the circle.
