# Gregory linear regression for radiative forcing and climate feedback

In the one-box linear energy balance after an abrupt constant forcing, the top-of-atmosphere imbalance is an exact affine function of surface warming, so a regression of imbalance on warming recovers the forcing as intercept, minus the feedback parameter as slope, and the equilibrium warming as the zero crossing.

Let $C > 0$, $\lambda > 0$ (climate feedback parameter, minus the total feedback parameter of the [equilibrium climate sensitivity](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md) page) and an abrupt effective forcing $F \ne 0$ applied at $t = 0$. The net downward top-of-atmosphere imbalance is $N(t) = F - \lambda\,\Delta T(t)$, and the warming obeys $C\,d\Delta T/dt = N(t)$ with $\Delta T(0) = 0$, as in the one-box balance whose constant-forcing solution is the [explicit relaxation solution](../../two-box-climate-response/scalar-relaxation.md).

**Theorem.** Then, with $\tau = C/\lambda$,

$$
\Delta T(t) = \frac{F}{\lambda}\bigl(1 - e^{-t/\tau}\bigr), \qquad N(t) = F\,e^{-t/\tau},
$$

and every point $\bigl(\Delta T(t), N(t)\bigr)$, $t \ge 0$, lies on the line $N = F - \lambda\,\Delta T$. The trajectory traverses this line monotonically from $(0, F)$ toward $(F/\lambda, 0)$ without reaching it. Consequently, for any $n \ge 2$ sample times $0 \le t_1 < \dots < t_n$, the ordinary least-squares regression of $N(t_k)$ on $\Delta T(t_k)$ has slope exactly $-\lambda$, intercept exactly $F$, and zero crossing $F/\lambda$; when $F = F_{2\times}$, the forcing of doubled carbon dioxide, the zero crossing is the equilibrium climate sensitivity $F_{2\times}/\lambda$.

Proof sketch: the solution is the explicit relaxation solution with initial value $0$, and $N = F - \lambda\Delta T$ holds by construction. Since $\Delta T$ is strictly monotone in $t$, distinct sample times give distinct abscissae, so the regression is well defined and, the points being exactly collinear, it returns that line.

Practice and caveats: Gregory and co-authors apply the regression to annual means of an abrupt carbon-dioxide quadrupling experiment, which yields the effective forcing (including rapid adjustments) without a separate fixed-temperature simulation. Internal variability scatters the points, so the estimates then carry sampling uncertainty. The exact line is a consequence of a fixed feedback parameter. A second, deep-ocean timescale alone does not curve the trajectory: with heat-uptake efficacy one, the two-box model still satisfies $N = F - \lambda\Delta T$ exactly. With deep-ocean heat uptake of [efficacy](ocean-heat-uptake-efficacy-and-pattern-effect.md) $\varepsilon \ne 1$ the points leave the line; for $\varepsilon > 1$ the early signed slope, about $-(\lambda + (\varepsilon - 1)\gamma)$, is more negative than the equilibrium slope $-\lambda$, and a free-intercept fit to early years then recovers neither $\lambda$ nor $F$ exactly.

## Depends on

- [Explicit relaxation solution of the one-box energy balance](../../two-box-climate-response/scalar-relaxation.md)
- [Equilibrium climate sensitivity and the feedback gain](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md)

## Proof depends on

- [Explicit relaxation solution of the one-box energy balance](../../two-box-climate-response/scalar-relaxation.md)

## Sources

- J. M. Gregory, W. J. Ingram, M. A. Palmer, et al., A new method for diagnosing radiative forcing and climate sensitivity, Geophys. Res. Lett. 31 (2004), L03205, [DOI:10.1029/2003GL018747](https://doi.org/10.1029/2003GL018747)
