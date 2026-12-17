# Simplex optimality, unboundedness, and improvement criteria

At a feasible simplex basis, nonpositive reduced costs certify primal–dual optimality, a positive reduced cost with nonpositive pivot column certifies unboundedness, and every legal pivot preserves feasibility without decreasing the objective.

Let $B$ be a feasible basis of $\max\{ c^\top x : A x = b,\; x \ge 0 \}$ with $A \in \mathbb{R}^{m \times n}$ of full row rank $m$, $\bar{b} = A_B^{-1} b \ge 0$, dual vector $y = (A_B^\top)^{-1} c_B$, and reduced costs $\bar{c}_N = c_N - A_N^\top y$.

1. (**Optimality criterion**) If $\bar{c}_j \le 0$ for all $j \in N$, then $x^B$ is an optimal primal solution, $y$ is an optimal dual solution for $\min\{ b^\top y : A^\top y \ge c \}$, and $c^\top x^B = b^\top y$.
2. (**Unboundedness criterion**) If there exists $j \in N$ with $\bar{c}_j > 0$ such that $d = A_B^{-1} A_j \le 0$, then for every $t \ge 0$ the vector $x(t)$ with $x(t)_B = \bar{b} - t d$, $x(t)_j = t$, and $x(t)_k = 0$ for $k \in N \setminus \{j\}$ is feasible with $c^\top x(t) = c^\top x^B + t \bar{c}_j \to +\infty$.
3. (**Pivot feasibility and monotonicity**) If $j \in N$ has $\bar{c}_j > 0$ and $i \in B$ has $d_i > 0$ attaining $\theta = \min_{k \in B,\, d_k > 0} \bar{b}_k / d_k$, then $B' = (B \setminus \{i\}) \cup \{j\}$ is a feasible basis with

$$
c^\top x^{B'} = c^\top x^B + \theta \bar{c}_j \ge c^\top x^B,
$$

with strict inequality whenever $\theta > 0$ (in particular, whenever $B$ is nondegenerate).

## Proof idea

For any feasible $x$, the dictionary identity $c^\top x = c^\top x^B + \bar{c}_N^\top x_N$ and $x_N \ge 0$ immediately yield (1) when $\bar{c}_N \le 0$, with $A^\top y \ge c$ and $b^\top y = c_B^\top A_B^{-1} b = c^\top x^B$ giving dual optimality by weak duality. Substituting $x(t)$ into $A x = b$ checks $A_B(\bar{b} - t d) + t A_j = b$, giving (2) when $d \le 0$. For (3), the Sherman–Morrison rank-one update confirms $\det(A_{B'}) \ne 0$ from $d_i > 0$, while the choice of $\theta$ ensures $\bar{b}_k - \theta d_k \ge 0$ for all $k \in B$ and $\bar{b}_i - \theta d_i = 0$.

## Depends on

- [Simplex dictionary, reduced costs, and pivot step](simplex-dictionary-and-reduced-costs.md)

## Proof depends on

- [Simplex dictionary, reduced costs, and pivot step](simplex-dictionary-and-reduced-costs.md)
- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 11 (§11.1), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- V. Chvátal, *Linear Programming*, W. H. Freeman, 1983, Ch. 3, ISBN 978-0-7167-1587-0
- D. Bertsimas and J. N. Tsitsiklis, *Introduction to Linear Optimization*, Athena Scientific, 1997, Ch. 3 (§3.1–3.3), <http://athenasc.com/linoptbook.html>
