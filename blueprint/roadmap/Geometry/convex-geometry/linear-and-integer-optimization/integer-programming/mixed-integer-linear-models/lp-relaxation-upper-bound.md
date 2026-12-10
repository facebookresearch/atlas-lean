# The LP relaxation bounds a mixed-integer maximum

Let $P=\{x\in\mathbb R^n:Ax\le b,\ x\ge0\}$, and let $P_I$ be its subset of points integral in each coordinate in $I$. Suppose the LP maximizing $c^{\mathsf T}x$ over $P$ has a finite optimal value $U$. Then $c^{\mathsf T}x\le U$ for every $x\in P_I$. In particular, if the mixed-integer program has an optimum, its value is at most $U$.

Indeed, a mixed-integer feasible point also satisfies every constraint of the relaxed program. Comparing its objective with the relaxed maximum proves the bound; the maximizing point of the relaxation need not itself obey the integrality constraints. The direction of the inequality here is for **maximization**.

## Depends on

- [Mixed-integer linear programs](mixed-integer-linear-program.md)
- [Objective function of a linear program](../../../linear-programming/objective.md)

## Proof depends on

None.

## Sources

- S. P. Bradley, A. C. Hax and T. L. Magnanti, [*Applied Mathematical Programming*, chapter 9](https://web.mit.edu/15.053/www/AMP-Chapter-09.pdf), Addison-Wesley (1977), §9.5, “Basic Procedure” (the maximization upper bound), and §9.6 (which constraints are relaxed in the mixed-integer case).
