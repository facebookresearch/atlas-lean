# Nonlocal maximum and comparison principles

For a nonlocal diffusion operator $\mathcal{L}_\delta$ with a nonnegative symmetric kernel $\gamma_\delta$, any weak subsolution of $-\mathcal{L}_\delta u \le 0$ in $\Omega$ achieves its essential supremum over $\Omega \cup \Omega_{\mathcal{I}}$ on the interaction collar $\Omega_{\mathcal{I}}$, giving a comparison principle for $-\mathcal{L}_\delta u + c u = f$ with $c \ge 0$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain, let $\delta > 0$, let $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$, and let $\gamma_\delta \ge 0$ be a symmetric kernel on $\widehat{\Omega} \times \widehat{\Omega}$ satisfying the nonlocal Poincaré–Friedrichs inequality on $V_{\delta, c}(\widehat{\Omega})$ (with $\Omega_{\mathcal{I}_d} = \Omega_{\mathcal{I}}$). Let $c \in L^\infty(\Omega)$ satisfy $c(x) \ge 0$ a.e. on $\Omega$.

**(1) Weak nonlocal maximum principle.** Suppose $u \in V_\delta(\widehat{\Omega})$ satisfies $M := \operatorname{ess\,sup}_{\Omega_{\mathcal{I}}} u < \infty$ and is a weak subsolution of $-\mathcal{L}_\delta u \le 0$ in $\Omega$, meaning

$$
B_\delta(u, v) \le 0 \qquad \text{for every } v \in V_{\delta, c}(\widehat{\Omega}) \text{ with } v \ge 0 \text{ a.e. on } \Omega.
$$

Then

$$
\operatorname{ess\,sup}_{\Omega} u \le \operatorname{ess\,sup}_{\Omega_{\mathcal{I}}} u.
$$

More generally, if $B_\delta(u, v) + \int_\Omega c u v\,dx \le 0$ for all nonnegative $v \in V_{\delta, c}(\widehat{\Omega})$, then

$$
\operatorname{ess\,sup}_\Omega u \le \max\Bigl(0,\, \operatorname{ess\,sup}_{\Omega_{\mathcal{I}}} u\Bigr).
$$

**(2) Comparison principle.** If $u, w \in V_\delta(\widehat{\Omega})$ satisfy $B_\delta(u - w, v) + \int_\Omega c(u - w)v\,dx \le 0$ for all nonnegative $v \in V_{\delta, c}(\widehat{\Omega})$ and $u \le w$ a.e. on $\Omega_{\mathcal{I}}$, then $u \le w$ a.e. on $\Omega$.

## Depends on

- [Nonlocal diffusion operator and energy bilinear form](nonlocal-diffusion-operator-and-bilinear-form.md)
- [Nonlocal Poincaré–Friedrichs inequality](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/nonlocal-poincare-friedrichs-inequality.md)

## Proof depends on

- [Nonlocal diffusion operator and energy bilinear form](nonlocal-diffusion-operator-and-bilinear-form.md)
- [Nonlocal Poincaré–Friedrichs inequality](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/nonlocal-poincare-friedrichs-inequality.md)

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *Analysis and Approximation of Nonlocal Diffusion Problems with Volume Constraints*, SIAM Review 54(4) (2012), 667–696](https://doi.org/10.1137/110833294), Section 5.1.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 2, Section 2.5.
