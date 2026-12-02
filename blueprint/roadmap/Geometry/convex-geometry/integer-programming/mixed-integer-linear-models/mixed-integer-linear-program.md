# Mixed-integer linear programs and their relaxations

Take a linear program with feasible region $P=\{x\in\mathbb R^n:Ax\le b,\ x\ge0\}$ and objective $\max c^{\mathsf T}x$. Designating a set of coordinates $I$ as integral restricts the feasible region to those $x\in P$ for which $x_i\in\mathbb Z$ for all $i\in I$. The other coordinates remain real. Designating all coordinates gives a pure integer linear program; designating none gives the original LP.

Dropping the integrality restrictions gives the LP relaxation. Every feasible mixed-integer point is feasible for the relaxation, so any finite upper bound on the relaxed maximization objective also bounds the mixed-integer objective. A fractional maximizer is not necessarily a mixed-integer feasible witness.

## Depends on

- [Linear program](../../linear-programming/linear-program.md)
- [Feasible region of a linear program](../../linear-programming/feasible.md)

## Proof depends on

None.

## Sources

- NEOS Guide, [“Integer Programming”](https://neos-guide.org/guide/types/integer/), problem definition and LP-based branch and bound; MOSEK, *Modeling Cookbook* 3.4.0, chapter 9, [mixed integer optimization](https://docs.mosek.com/modeling-cookbook/mio.html).
