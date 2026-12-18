# Schaaf's theorem on traveling waves of parabolic functional differential (delayed reaction-diffusion) equations

For delayed reaction–diffusion equations with quasimonotone kinetics, every monostable front speed is at least the linear speed $c_{\mathrm{lin}}(\tau)$ of a delayed characteristic equation, with equality of the minimal speed under a KPP-type bound, and bistable fronts have a unique speed.

Let $\tau \ge 0$ and $f \in C^2(\mathbb{R}^2)$ with $f(0, 0) = f(1, 1) = 0$ and $\partial_2 f \ge 0$ on $[0, 1]^2$ (quasimonotone in the delayed argument). Consider $u_t(t, x) = u_{xx}(t, x) + f(u(t, x), u(t - \tau, x))$ on $\mathbb{R}$. In the monostable case assume $f(u, u) > 0$ on $(0, 1)$ and $a + b > 0$, where $a = \partial_1 f(0, 0)$, $b = \partial_2 f(0, 0) \ge 0$, and let $c_{\mathrm{lin}}(\tau)$ be the least $c > 0$ for which $\lambda^2 - c\lambda + a + b\,e^{-\lambda c\tau} = 0$ has a positive real root $\lambda$.

**Theorem (Schaaf 1987).** Under the hypotheses above, in the monostable case every monotone front $u = U(x - ct)$ with $U(-\infty) = 1$, $U(+\infty) = 0$ has $c \ge c_{\mathrm{lin}}(\tau)$; if in addition $f(u, v) \le au + bv$ on $[0, 1]^2$, monotone fronts exist exactly for $c \ge c_{\mathrm{lin}}(\tau)$, so that

$$
c^*(\tau) = c_{\mathrm{lin}}(\tau), \qquad c_{\mathrm{lin}}(0) = 2\sqrt{a + b}, \qquad \tau \mapsto c_{\mathrm{lin}}(\tau) \text{ nonincreasing} .
$$

Without the KPP-type bound the minimal speed may be larger: for $\tau = 0$ and $f(u, v) = u(1 - u)(1 + 8u)$ the minimal speed is $5/2 > 2$. In the bistable quasimonotone case there is a unique wave speed. Monotonicity in $\tau$ holds because $b \ge 0$ and increasing $\tau$ lowers the term $b\,e^{-\lambda c\tau}$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Delayed reaction–diffusion equations and the travelling-wave functional differential equation
2. Linearization at zero and the delayed characteristic equation giving the lower bound on speeds
3. Super-solutions under the KPP-type bound, existence of fronts for every speed above the linear speed, and the bistable case

## Sources

- [K. W. Schaaf, *Asymptotic behavior and traveling wave solutions for parabolic functional-differential equations*, Trans. Amer. Math. Soc. 302 (1987), 587-615](https://doi.org/10.1090/s0002-9947-1987-0891637-2)
