# Canonical Lur'e state-space realizations of GD, Heavy-Ball, and Nesterov AGD

Fixed-step gradient descent, Polyak's Heavy-Ball method, and constant-momentum Nesterov accelerated gradient descent admit explicit one- and two-state LTI realizations $(A, B, C, 0)$ in the Lur'e feedback form, unified by a three-parameter family $(\alpha, \beta, \gamma)$.

Let $\alpha > 0$ be a step size and $\beta, \gamma \in \mathbb{R}$ momentum parameters. The unified two-state first-order iteration

$$
x_{k+1} = x_k + \beta(x_k - x_{k-1}) - \alpha \nabla f(y_k), \qquad y_k = x_k + \gamma(x_k - x_{k-1})
$$

has Lur'e state $\xi_k := (x_k, x_{k-1})^\top$ and state-space matrices $D = 0$ and

$$
A = \begin{pmatrix} 1 + \beta & -\beta \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} -\alpha \\ 0 \end{pmatrix}, \qquad C = \begin{pmatrix} 1 + \gamma & -\gamma \end{pmatrix}.
$$

Its three canonical specializations are:

1. **Gradient descent ($\beta = \gamma = 0$):** reduces to the $1$-state realization $A = 1$, $B = -\alpha$, $C = 1$, $D = 0$ with state $\xi_k = x_k$.
2. **Polyak's Heavy-Ball method ($\gamma = 0$, $\beta \in (0, 1)$):** evaluates the gradient at the current iterate $y_k = x_k$, giving $C = (1, 0)$.
3. **Nesterov's accelerated gradient method ($\gamma = \beta \in (0, 1)$):** evaluates the gradient at the extrapolated point $y_k = x_k + \beta(x_k - x_{k-1})$, giving $C = (1 + \beta, -\beta)$.

For every $(\alpha, \beta, \gamma)$, every minimizer $x_\star$ of $f$ ($\nabla f(x_\star) = 0$) generates the fixed point $\xi_\star = (x_\star, x_\star)^\top$ with $A \xi_\star = \xi_\star$ and $C \xi_\star = x_\star$.

## Depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)
- [Gradient descent with a step schedule](../../gradient-descent/gradient-descent-trajectory.md)
- [Nesterov's accelerated gradient method for smooth convex functions](../../accelerated-gradient-methods/nesterov-accelerated-gradient-method.md)

## Proof depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Section 4.1, Table 1, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
- B. T. Polyak, "Some methods of speeding up the convergence of iteration methods," *USSR Computational Mathematics and Mathematical Physics* 4(5):1–17, 1964, [doi:10.1016/0041-5553(64)90137-5](https://doi.org/10.1016/0041-5553(64)90137-5).
