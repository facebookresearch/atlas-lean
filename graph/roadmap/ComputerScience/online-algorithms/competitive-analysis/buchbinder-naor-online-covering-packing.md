# Buchbinder–Naor: online primal-dual algorithms for covering and packing

Buchbinder and Naor gave primal-dual algorithms for fractional covering linear programs whose constraints arrive online: $O(\log d)$-competitive for 0/1 coefficients, where $d$ bounds the number of variables per constraint, with a matching guarantee for the dual online packing problem, and $O(\log n)$-competitive for general nonnegative coefficients.

**Theorem (Buchbinder–Naor, 2009).** Fix costs $c_1, \dots, c_n > 0$. In the *online fractional covering problem*, constraints $\sum_{i=1}^n a_{ij} x_i \ge 1$, $j = 1, 2, \dots, m$, with $a_{ij} \ge 0$ and at least one $a_{ij} > 0$ in each constraint, arrive one at a time; the algorithm maintains $x \ge 0$, may only increase coordinates of $x$, and must satisfy each constraint when it arrives. Its cost is $\sum_i c_i x_i$, compared with the offline optimum $\mathrm{OPT} = \min\{\sum_i c_i x_i : x \ge 0,\ \sum_i a_{ij} x_i \ge 1 \ \forall j\}$. In the dual *online fractional packing problem*, the variables $y_j \ge 0$ of $\max \sum_j y_j$ subject to $\sum_j a_{ij} y_j \le c_i$ for all $i$ arrive one at a time with their coefficient columns $(a_{ij})_i$, and $y_j$ may be set only in round $j$; by linear programming duality both problems have the same optimum value.

(a) Suppose every $a_{ij} \in \{0, 1\}$ and every constraint has at most $d \ge 1$ nonzero coefficients, with $d$ known in advance. There is a deterministic online algorithm for fractional covering with cost at most $O(\log(1 + d)) \cdot \mathrm{OPT}$, and a deterministic online algorithm for fractional packing that never violates a packing constraint and has value at least $\mathrm{OPT}/O(\log(1 + d))$.

(b) For general coefficients $a_{ij} \ge 0$ and every $B > 0$, there is a deterministic online algorithm that maintains $\sum_i a_{ij} x_i \ge 1/B$ for every arrived constraint $j$ and has cost $O(\log(2n)/B) \cdot \mathrm{OPT}$; with $B = 1$ it is a feasible $O(\log(2n))$-competitive algorithm.

The logarithms are guarded: for $d = 1$ each constraint contains a single variable and the problem is solved exactly online, consistent with $\log(1+d) \gt 0$.

## Expansion

For (a), the following continuous scheme gives explicit constants. When constraint $j$ with support $S_j = \{i : a_{ij} = 1\}$ arrives unsatisfied, increase a new dual variable $y_j$ continuously from $0$ and simultaneously increase $x_i$ for $i \in S_j$ at rate

$$
\frac{d x_i}{d y_j} = \frac{1}{c_i}\Bigl(x_i + \frac{1}{d}\Bigr),
$$

until $\sum_{i \in S_j} x_i = 1$. While the constraint is unsatisfied the primal cost grows at rate $\sum_{i \in S_j} c_i \frac{dx_i}{dy_j} = \sum_{i \in S_j} x_i + |S_j|/d \lt 1 + 1 = 2$, so the final primal cost is at most $2\sum_j y_j$. Solving the differential equation shows $x_i \ge \frac{1}{d}\bigl(\exp(\sum_{j \ni i} y_j / c_i) - 1\bigr)$, and $x_i \le 1$ at all times because $x_i$ only grows while some constraint containing $i$ has total less than $1$. Hence $\sum_{j \ni i} y_j \le c_i \ln(1 + d)$, so $y/\ln(1+d)$ is feasible for the packing program; weak duality gives cost at most $2\ln(1 + d) \cdot \mathrm{OPT}$. The scaled dual $y/\ln(1 + d)$ is itself an online packing solution (each $y_j$ is fixed in round $j$ and the factor is known in advance) of value at least $\mathrm{OPT}/(2\ln(1+d))$. For general nonnegative coefficients this scheme can fail: a coefficient $a_{ij}$ much larger than $1$ makes the cost rate $\sum_i a_{ij} x_i + \sum_i a_{ij}/d$ unbounded, and a coefficient much smaller than $1$ means that $x_i = 1$ no longer satisfies the constraint. The source therefore uses for (b) a separate scheme that works in phases with a doubled guess of $\mathrm{OPT}$, increases $x_i$ exponentially in $\frac{\log(2n)}{c_i}\sum_k a_{ik} y_k$ from a starting value proportional to the current guess, and restarts the dual in each phase. Dividing the covering vector by $B$ scales both its cost and the guaranteed right-hand side by $1/B$. The integral online set cover problem, which is obtained from (a) by additional online rounding, is a different result and is not claimed here.

Key unstated prerequisites needed before this node is ready for formalization:

- Weak and strong linear programming duality for the covering program $\min\{c^\top x : A^\top x \ge \mathbf{1}, x \ge 0\}$ and the packing program $\max\{\mathbf{1}^\top y : Ay \le c, y \ge 0\}$.
- The online covering and packing models: monotone primal variables, and dual variables fixed in the round in which they arrive.
- Solution of the linear differential inequality $\frac{dx}{dy} = \frac{1}{c}(x + \frac1d)$ and the resulting exponential lower bound on $x_i$.
- The phase-based doubling scheme for general nonnegative coefficients and its analysis (claims on the primal and dual values per phase).

## Depends on

- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Proof depends on

- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- N. Buchbinder and J. Naor, “Online Primal-Dual Algorithms for Covering and Packing”, *Mathematics of Operations Research* 34(2) (2009), 270–286, [doi:10.1287/moor.1080.0363](https://doi.org/10.1287/moor.1080.0363) (Theorem 3.2 for 0/1 coefficients with at most $d$ nonzeros per constraint, and Theorem 4.1 for general nonnegative coefficients).
