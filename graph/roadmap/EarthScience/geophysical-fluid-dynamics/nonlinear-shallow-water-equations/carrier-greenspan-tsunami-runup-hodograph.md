# Carrier–Greenspan hodograph transformation and run-up on a plane beach

Carrier and Greenspan (1958) state that the nonlinear one-dimensional shallow-water equations on a uniformly sloping beach are transformed exactly by a hodograph change of variables into a linear axisymmetric wave equation on a fixed half-line, yielding exact nonbreaking tsunami run-up formulas and a sharp wave-breaking threshold.

Consider the one-dimensional nonlinear shallow-water equations over a beach of constant slope $\alpha > 0$ (undisturbed depth $h_0(x) = \alpha x$ for $x > 0$) in dimensionless variables where total depth is $h = x + \eta > 0$ and horizontal velocity is $u$:

$$
\partial_t h + \partial_x(h u) = 0, \qquad \partial_t u + u\,\partial_x u + \partial_x \eta = 0.
$$

Define the hodograph variables $\sigma = 4\sqrt{h} \ge 0$ and $\lambda = 2(t - u)$, and seek a potential $\phi(\sigma, \lambda)$ such that $u = -\sigma^{-1}\partial_\sigma \phi$ and $\eta = \frac{1}{4}\partial_\lambda\phi - \frac{1}{2}u^2$. The signs go with $x$ increasing offshore, where the Riemann invariants are $u \pm 2\sqrt{h} - t$. Carrier and Greenspan (1958, Sections 2–3, eqs. (2.6)–(3.7), pp. 99–104) and Synolakis (1987, Section 2) state that:

1. wherever the transformation Jacobian $\partial(x, t)/\partial(\sigma, \lambda)$ is nonzero, $(h, u)$ solves the nonlinear shallow-water equations if and only if $\phi$ satisfies the linear cylindrical wave equation on the fixed half-line $\sigma > 0$,

    $$
    \partial_{\lambda\lambda}\phi - \partial_{\sigma\sigma}\phi - \frac{1}{\sigma}\,\partial_\sigma\phi = 0,
    $$

    with the moving shoreline mapped to the fixed boundary $\sigma = 0$ and physical coordinates recovered from $x = \frac{1}{16}\sigma^2 - \frac{1}{4}\partial_\lambda\phi + \frac{1}{2}u^2$ and $t = \frac{1}{2}\lambda + u$;

2. for the standing-wave potential $\phi(\sigma, \lambda) = A\,J_0(\sigma)\cos\lambda$ ($A > 0$, $J_0$ the zeroth-order Bessel function), the shoreline position is $x_s(\lambda) = \frac{1}{4}A\sin\lambda + \frac{1}{8}A^2\cos^2\lambda$ (shoreline elevation $\eta_s = -x_s$), and near the shoreline the Jacobian satisfies $\partial(x, t)/\partial(\sigma, \lambda) = \frac{\sigma}{16}(1 - A\sin\lambda)^2 + o(\sigma)$ as $\sigma \to 0^+$, so the solution remains a classical (smooth, single-valued) solution near the shoreline for all time if and only if $A < 1$; for $A < 1$ the shoreline elevation $\eta_s$ has greatest value $A/4$ (the maximum vertical run-up $R = A/4$) and least value $-A/4$.

## Depends on

- [Riemann invariants of shallow water are transported at positive depth](shallow-water-riemann-invariant-transpor.md)

## Proof depends on

- [Riemann invariants of shallow water are transported at positive depth](shallow-water-riemann-invariant-transpor.md)

## Sources

- G. F. Carrier and H. P. Greenspan, *Water waves of finite amplitude on a sloping beach*, J. Fluid Mech. 4(1) (1958), 97–109, [DOI:10.1017/s0022112058000331](https://doi.org/10.1017/s0022112058000331), Sections 2–3, eqs. (2.6)–(3.7), pp. 99–104 (not read; unverified).
- C. E. Synolakis, *The runup of solitary waves*, J. Fluid Mech. 185 (1987), 523–545, [DOI:10.1017/s002211208700329x](https://doi.org/10.1017/s002211208700329x), Section 2 (not read; unverified).
