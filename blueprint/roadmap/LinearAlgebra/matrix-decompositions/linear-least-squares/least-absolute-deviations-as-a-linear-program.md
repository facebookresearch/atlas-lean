# Least absolute deviations as a linear program

Let $X \in \mathbb{R}^{T\times n}$, $y \in \mathbb{R}^T$ and $\eta \ge 0$, and write $\mathbf 1$ for vectors of ones. The *regularized least-absolute-deviations* problem is

$$\min_{b\in\mathbb{R}^n}\ \lVert y - Xb\rVert_1 + \eta\lVert b\rVert_1,$$

and $\eta = 0$ gives the least-absolute-deviations (LAD) problem.

1. *Primal programs.* The problem has the same optimal value as the linear program

    $$\min\ \mathbf 1^\top\upsilon^+ + \mathbf 1^\top\upsilon^- + \eta\mathbf 1^\top\phi^+ + \eta\mathbf 1^\top\phi^-\quad\text{s.t.}\quad \upsilon^+ - \upsilon^- + X\phi^+ - X\phi^- = y,\ \ \upsilon^\pm \ge 0,\ \phi^\pm \ge 0 .$$

    Moreover $b = \phi^+ - \phi^-$ for an optimal solution of the program solves the problem. For $\eta = 0$ the program may take $b$ free in place of $\phi^+ - \phi^-$. Its value is
    also that of $\min\mathbf 1^\top g$ subject to $-g \le y - Xb \le g$.

2. *Complementarity.* At every optimal solution, $\upsilon^+_t\upsilon^-_t = 0$ for each $t$, and, if $\eta > 0$, $\phi^+_i\phi^-_i = 0$ for each $i$.
3. *Dual programs.* The optimal value also equals that of

    $$\max_{q\in\mathbb{R}^T}\ y^\top q\quad\text{s.t.}\quad -\eta\mathbf 1 \le X^\top q \le \eta\mathbf 1,\ \ -\mathbf 1 \le q \le \mathbf 1 .$$

    For $\eta = 0$ the first constraint reads $X^\top q = 0$.

*Proof.*

*Part 1.* For any feasible point,

$$\lvert y_t - (Xb)_t\rvert = \lvert\upsilon^+_t - \upsilon^-_t\rvert \le \upsilon^+_t + \upsilon^-_t,$$

and $\lvert b_i\rvert \le \phi^+_i + \phi^-_i$. So the program's objective is at least the
problem's objective at $b = \phi^+ - \phi^-$. Conversely, a given $b$ is attained by the feasible point with $\upsilon^\pm = (y - Xb)^\pm$ and $\phi^\pm = b^\pm$, the positive and negative parts. The
version with free $b$ and the version with $g$ follow the same way, using $\lvert y_t - (Xb)_t\rvert \le g_t$.

*Part 2.* If $\upsilon^+_t, \upsilon^-_t > 0$, subtracting $\min(\upsilon^+_t, \upsilon^-_t)$ from both keeps feasibility and lowers the objective. The same holds for $\phi^\pm_i$ when $\eta > 0$.

*Part 3.* Write $q = q^+ - q^-$ with $q^\pm \ge 0$. The dual program is then the program $\max c^\top x$, $x \ge 0$, $Ax \le b'$ with:

- variables $x = (q^+, q^-)$;
- $c = (y, -y)$;
- constraint rows $\pm(q^+ - q^-) \le \mathbf 1$ and $\pm X^\top(q^+ - q^-) \le \eta\mathbf 1$.

The program is feasible, at $x = 0$, and its objective is bounded above by $\lVert y\rVert_1$. By
[strong linear programming duality](../../../Geometry/convex-geometry/linear-programming/strong-linear-programming-duality.md) its value equals the minimum of $b'^\top z$ over
$z = (u, v, w, s) \ge 0$ with $A^\top z \ge c$. Here $A^\top z \ge c$ reads $u - v + Xw - Xs \ge y$ and $-(u - v + Xw - Xs) \ge -y$, that is
$u - v + X(w - s) = y$. The objective is

$$b'^\top z = \mathbf 1^\top u + \mathbf 1^\top v + \eta\mathbf 1^\top w + \eta\mathbf 1^\top s .$$

This is the primal program of part 1 with $\upsilon^+ = u$, $\upsilon^- = v$,
$\phi^+ = w$ and $\phi^- = s$. $\square$

The source states these formulations in its Section 4.3 and recovers $b$ as the multipliers of the dual constraints. Its comparison of the methods'
robustness and cost is not stated here. The proof is this page's own.

## Depends on

None.

## Proof depends on

- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-programming/strong-linear-programming-duality.md)

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 4.3, equations (23)–(41).
