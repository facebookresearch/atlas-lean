# A negative Phase I optimum shows infeasibility

Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$ with $b \ge 0$, inequalities between vectors being componentwise, and consider the [Phase I auxiliary program](phase-i-auxiliary-program.md) of the system $Ax = b$, $x \ge 0$, which maximizes $w' = -\sum_{i=1}^m x^a_i$. If $x \in \mathbb{R}^n$ satisfies $Ax = b$ and $x \ge 0$, then $(x, x^a)$ with $x^a = 0$ is a feasible solution of the auxiliary program with $w' = 0$. Consequently, if the auxiliary program has an optimal solution with $w' < 0$, then no $x \ge 0$ satisfies $Ax = b$: for every $c \in \mathbb{R}^n$ the linear program of maximizing $c^\top x$ subject to $Ax = b$ and $x \ge 0$ is infeasible.

## Remarks

The source's claims beyond the statement above. Of the outcomes of the simplex method on the auxiliary program, the source states: "$w' < 0$ at optimality. This means that the original LP $(P)$ is infeasible. Indeed, if $x$ is feasible in $(P)$ then $(x, x^a = 0)$ is feasible in $(Q)$ with value $w' = 0$." (§2.5, p. LP-15).

## Depends on

- [Phase I auxiliary program](phase-i-auxiliary-program.md)

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", outcome 2, p. LP-15.
