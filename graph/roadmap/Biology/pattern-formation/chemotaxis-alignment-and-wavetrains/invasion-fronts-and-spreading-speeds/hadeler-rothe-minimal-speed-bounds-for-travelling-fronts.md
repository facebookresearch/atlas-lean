# Hadeler-Rothe theorem on existence and minimal-speed bounds for travelling fronts of monostable nonlinear diffusion equations

Monostable fronts of $u_t = u_{xx} + f(u)$ exist exactly for speeds $c \ge c^*$, with $2\sqrt{f'(0)} \le c^* \le 2\sqrt{\sup f(u)/u}$, so the minimal speed is linearly determined whenever $f(u) \le f'(0)u$.

Let $f \in C^1([0, 1])$ with $f(0) = f(1) = 0$, $f > 0$ on $(0, 1)$ and $f'(0) > 0$. Consider $u_t = u_{xx} + f(u)$ on $\mathbb{R}$ and traveling fronts $u = U(x - ct)$, $U$ decreasing, $U(-\infty) = 1$, $U(+\infty) = 0$.

**Theorem (Hadeler–Rothe 1975).** Under the hypotheses above there is $c^* > 0$ such that fronts exist if and only if $c \ge c^*$, and

$$
2\sqrt{f'(0)} \le c^* \le 2\sqrt{\sup_{0 < u \le 1} \frac{f(u)}{u}} .
$$

In particular $c^* = 2\sqrt{f'(0)}$ if $f(u) \le f'(0)u$ on $[0, 1]$ (as for logistic growth), while for suitable cubic nonlinearities the lower bound is strict and the front is pushed.

## Depends on

None.

## Proof depends on

- [Kolmogorov–Petrovsky–Piskunov: fronts exist at every speed $c \ge 2\sqrt{rD}$](../../../../Biology/pattern-formation/fisher-kpp-travelling-waves/exists-is-front-of-le.md)
- [The minimal speed is the least Fisher–KPP front speed](../../../../Biology/pattern-formation/fisher-kpp-travelling-waves/is-least-front-speeds.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phase-plane formulation and monotonicity of trajectories in the speed
2. Comparison functions giving the lower and upper bounds
3. Linear determinacy criterion and examples with strict lower bound

## Sources

- [K. P. Hadeler and F. Rothe, *Travelling fronts in nonlinear diffusion equations*, J. Math. Biol. 2 (1975), 251-263](https://doi.org/10.1007/BF00277154)
