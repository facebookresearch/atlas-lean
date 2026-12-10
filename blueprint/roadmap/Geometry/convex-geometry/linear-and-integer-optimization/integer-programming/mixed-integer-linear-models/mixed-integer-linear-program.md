# Mixed-integer linear programs

Take a linear program with feasible region $P=\{x\in\mathbb R^n:Ax\le b,\ x\ge0\}$ and objective $\max c^{\mathsf T}x$. Choose a set $I\subseteq\{1,\ldots,n\}$ of coordinates. Require $x_i\in\mathbb Z$ for each $i\in I$ and leave the other coordinates real. The resulting optimization problem is mixed-integer when some but not all coordinates are required to be integral. Requiring all coordinates to be integral gives a pure integer linear program; with no integrality requirements one has the original LP.

The **LP relaxation** drops those integrality requirements while keeping the objective and all linear constraints. Feasibility in the relaxation therefore need not provide a feasible integer assignment.

## Depends on

- [Linear program](../../../linear-programming/linear-program.md)
- [Feasible region of a linear program](../../../linear-programming/feasible.md)

## Proof depends on

None.

## Sources

- S. P. Bradley, A. C. Hax and T. L. Magnanti, [*Applied Mathematical Programming*, chapter 9](https://web.mit.edu/15.053/www/AMP-Chapter-09.pdf), Addison-Wesley (1977), opening formulation and §9.5, “Basic Procedure”; §9.6 applies the same construction with continuous variables present.
- MOSEK, [*Modeling Cookbook*, version 3.4.0, chapter 9](https://docs.mosek.com/modeling-cookbook/mio.html), formulation (9.1).
