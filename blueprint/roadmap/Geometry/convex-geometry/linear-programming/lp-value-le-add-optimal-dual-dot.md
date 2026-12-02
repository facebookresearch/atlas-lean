# Optimal dual solutions are supergradients of the LP value function

For a real
$m \times n$ matrix $A$ and $c \in \mathbb{R}^n$, let $V(d)$ be the extended-real supremum of
$c^{\mathsf T}x$ over $x \ge 0$, $Ax \le d$, with $V(d) = -\infty$ when infeasible. Suppose
this primal problem is feasible and its objective is bounded above at $d = b$. If $y \ge 0$,
$A^{\mathsf T}y \ge c$, and $y$ minimizes $b^{\mathsf T}y$ over dual-feasible vectors, then
$V(b') \le V(b) + y^{\mathsf T}(b' - b)$ for every $b' \in \mathbb{R}^m$. Vector inequalities
are componentwise.

This is the LP maximization form of Boyd and Vandenberghe, *Convex Optimization*, §5.6.2,
inequality (5.57), p. 250.
