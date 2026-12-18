# Fife–McLeod global exponential stability theorem for bistable fronts

This node covers P. C. Fife and J. B. McLeod's theorem (1977) on existence, uniqueness, and global exponential stability (up to spatial shift) of traveling fronts in one-dimensional bistable (strong Allee effect / Nagumo) reaction–diffusion equations. Consider $\partial_t u = \partial_{xx} u + f(u)$ on $\mathbb{R}$, where $f \in C^1([0, 1])$ is bistable: $f(0) = f(\alpha) = f(1) = 0$ for some $\alpha \in (0, 1)$, $f < 0$ on $(0, \alpha)$, $f > 0$ on $(\alpha, 1)$, and $f'(0) < 0, f'(1) < 0$. Fife and McLeod proved:

1. There exists a unique wave speed $c \in \mathbb{R}$ (whose sign matches $\int_0^1 f(s)\,ds$) and a unique strictly decreasing traveling front $U(\xi)$ (up to translation) joining $U(-\infty) = 1$ to $U(+\infty) = 0$.
2. For every initial datum $0 \le u_0 \le 1$ satisfying $\liminf_{x \to -\infty} u_0(x) > \alpha$ and $\limsup_{x \to +\infty} u_0(x) < \alpha$, there exist constants $x_0 \in \mathbb{R}$ and $K, \omega > 0$ such that

    $$
    \sup_{x \in \mathbb{R}} \bigl|u(t, x) - U(x - c t - x_0)\bigr| \le K\, e^{-\omega t} \qquad (t \ge 0).
    $$

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phase-plane shooting proof of existence and uniqueness of the bistable traveling front $(U, c)$ and the integral speed-sign identity $c \int (U')^2 = \int_0^1 f(s)\,ds$.
2. Construction of Fife–McLeod parabolic sub- and supersolutions squeezing $u(t, x)$ exponentially between two translated copies of $U$.
3. Lyapunov / weighted-$L^2$ stability argument proving convergence to a unique asymptotic phase shift $x_0$ at exponential rate $\omega > 0$.

## Sources

- P. C. Fife and J. B. McLeod, "The approach of solutions of nonlinear diffusion equations to travelling front solutions", *Archive for Rational Mechanics and Analysis* 65 (1977), 335–361.
