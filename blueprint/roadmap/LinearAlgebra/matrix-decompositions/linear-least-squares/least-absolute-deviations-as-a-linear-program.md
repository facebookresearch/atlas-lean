# Least absolute deviations as a linear program

Let $X \in \mathbb{R}^{T\times n}$, $y \in \mathbb{R}^T$ and $\eta \ge 0$, and write $\mathbf 1$ for vectors of ones. The *regularized least-absolute-deviations* problem is

$$\min_{b\in\mathbb{R}^n}\ \lVert y - Xb\rVert_1 + \eta\lVert b\rVert_1,$$

and $\eta = 0$ gives the least-absolute-deviations (LAD) problem.

1. *Primal programs.* The problem has the same optimal value as the linear program

    $$\min\ \mathbf 1^\top\upsilon^+ + \mathbf 1^\top\upsilon^- + \eta\mathbf 1^\top\phi^+ + \eta\mathbf 1^\top\phi^-\quad\text{s.t.}\quad \upsilon^+ - \upsilon^- + X\phi^+ - X\phi^- = y,\ \ \upsilon^\pm \ge 0,\ \phi^\pm \ge 0 .$$

    Moreover $b = \phi^+ - \phi^-$ for an optimal solution of the program solves the problem. For $\eta = 0$ the program may take $b$ free in place of $\phi^+ - \phi^-$. Its value is
    also that of $\min\mathbf 1^\top g$ subject to $-g \le y - Xb \le g$.

2. *Complementarity.* For $\eta = 0$, with $b$ free, $\upsilon^+_t$ and $\upsilon^-_t$ cannot both be strictly positive at an optimal solution, for each $t$.
3. *Dual programs.* The dual of the program in part 1 is

    $$\max_{q\in\mathbb{R}^T}\ y^\top q\quad\text{s.t.}\quad -\eta\mathbf 1 \le X^\top q \le \eta\mathbf 1,\ \ -\mathbf 1 \le q \le \mathbf 1 .$$

    For $\eta = 0$ the first constraint reads $X^\top q = 0$.

## Depends on

None.

## Proof depends on

- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-programming/strong-linear-programming-duality.md)

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 4.3, equations (23)–(41).
