# Supercritical and subcritical planar Hopf bifurcation

Let $\dot{x} = F(x, \mu)$ be a $C^5$ planar ODE family with $F(0, \mu) = 0$ whose Jacobian eigenvalues $\alpha(\mu) \pm i\omega(\mu)$ satisfy $\alpha(0) = 0$, $\omega_0 = \omega(0) > 0$, $\alpha'(0) \ne 0$, and $\ell_1(0) \ne 0$. Then a unique branch of small periodic orbits bifurcates from the origin, stable if $\ell_1(0) < 0$ and unstable if $\ell_1(0) > 0$.

## Statement

Under the hypotheses above, there exist $\varepsilon_0 > 0$ and a neighborhood $V \subseteq \mathbb{R}^2$ of $0$ such that for $\mu \in (-\varepsilon_0, \varepsilon_0)$:

1. If $\alpha(\mu)\, \ell_1(0) \ge 0$, then $\{0\}$ is the only nonempty invariant set of the flow contained in $V$ (no small periodic orbit exists in $V$).
2. If $\alpha(\mu)\, \ell_1(0) < 0$, then there is a unique periodic orbit $\Gamma_\mu \subset V$ surrounding $0$, with amplitude and minimal period satisfying

    $$
    \max_{x \in \Gamma_\mu} \|x\| = \Theta\bigl(\sqrt{|\mu|}\bigr), \qquad T(\mu) = \frac{2\pi}{\omega_0} + O(|\mu|).
    $$

3. The periodic orbit $\Gamma_\mu$ is orbitally asymptotically stable if $\ell_1(0) < 0$ (**supercritical Hopf bifurcation**) and orbitally unstable if $\ell_1(0) > 0$ (**subcritical Hopf bifurcation**). In particular, when $\alpha'(0) > 0$ and $\ell_1(0) < 0$, a stable equilibrium loses stability at $\mu = 0$ and transfers stability to the emerging limit cycle for $\mu > 0$.

## Proof idea

In polar coordinates $w = r e^{i\theta}$ of the Poincaré normal form, $\dot{r} = r(\alpha(\mu) + \omega_0 \ell_1(\mu) r^2 + O(r^4))$ and $\dot{\theta} = \omega(\mu) + O(r^2)$. For $r$ small, $\dot{\theta} > 0$, so the return map $P_\mu(r)$ on the positive half-axis $\theta = 0$ satisfies

$$
P_\mu(r) - r = r\left(e^{2\pi\alpha(\mu)/\omega(\mu)} - 1 + 2\pi \ell_1(0) r^2 + O\bigl(|\mu|r^2 + r^4\bigr)\right).
$$

Dividing by $r > 0$ and applying the implicit function theorem in $(r^2, \mu)$ yields the unique positive fixed point $r(\mu)$ for $\alpha(\mu)\ell_1(0) < 0$ with $P_\mu'(r(\mu)) = 1 + 4\pi \ell_1(0) r(\mu)^2 + o(\mu)$, whose comparison with $1$ determines orbital stability.

## Depends on

- [Planar Hopf normal form and first Lyapunov coefficient](planar-hopf-normal-form-and-first-lyapunov-coefficient.md)

## Proof depends on

- [Planar Hopf normal form and first Lyapunov coefficient](planar-hopf-normal-form-and-first-lyapunov-coefficient.md)
- [Smooth dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)

## Sources

- Yu. A. Kuznetsov, [*Elements of Applied Bifurcation Theory*](https://doi.org/10.1007/978-1-4757-3978-7), 3rd ed., Springer, 2004, Section 3.5, Theorem 3.3 (Andronov–Hopf bifurcation in the plane).
- J. E. Marsden and M. McCracken, [*The Hopf Bifurcation and Its Applications*](https://doi.org/10.1007/978-1-4612-6374-6), Springer, 1976, Section 3, Theorem 3.1.
- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 3.4, Theorem 3.4.2.
