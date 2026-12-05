# Equilibria and Hopf threshold of the Suarez–Schopf delayed-action ENSO oscillator

In the Suarez–Schopf delayed-action oscillator for ENSO, coupling local Bjerknes amplification with a delayed negative equatorial wave reflection produces two equilibrium regimes ($a \le b$ and $a > b$), with an explicit linear Hopf threshold around the rest state for $0 < a < b$ and around the nontrivial equilibria for $a > b$.

Let $a, b, c, \tau > 0$, representing local [Bjerknes feedback](bjerknes-positive-ocean-atmosphere-feedback.md) growth rate $a$, delayed negative thermocline feedback amplitude $b$ (mediated by westward [equatorial Rossby waves reflecting into eastward equatorial Kelvin waves](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md) over transit time $\tau$), and cubic nonlinear damping $c$. Consider the scalar delay differential equation

$$
\frac{dT}{dt}(t) = a\,T(t) - b\,T(t - \tau) - c\,T(t)^3.
$$

**Equilibria.** A constant state $T^* \in \mathbb{R}$ is an equilibrium if and only if $T^*(a - b - c(T^*)^2) = 0$. Thus $T^* = 0$ is the unique real equilibrium when $a \le b$, whereas two symmetric nonzero equilibria $T_\pm = \pm\sqrt{(a - b)/c}$ bifurcate supercritically when $a > b$.

**Linear Hopf threshold at $T = 0$ ($0 < a < b$).** Linearizing about $T = 0$ yields the characteristic equation $\lambda = a - b\,e^{-\lambda\tau}$. In the strong-delayed-feedback regime $0 < a < b$, a pure-imaginary characteristic root $\lambda = i\omega$ with $\omega > 0$ exists if and only if $\cos(\omega\tau) = a/b$ and $\sin(\omega\tau) = \omega/b$, which uniquely fixes the neutral frequency and first critical delay

$$
\omega = \sqrt{b^2 - a^2} > 0, \qquad \tau_c = \frac{\arccos(a/b)}{\sqrt{b^2 - a^2}} > 0.
$$

At this critical delay $\tau = \tau_c$, the neutral oscillation period $P = 2\pi/\omega = 2\pi/\sqrt{b^2 - a^2}$ satisfies $P/\tau_c = 2\pi/\arccos(a/b) > 4$.

**Original Suarez–Schopf regime ($a > b > 0$).** When $a > b$ (corresponding to $\alpha = b/a \in (0, 1)$ in Suarez and Schopf 1988), $f(\lambda) = \lambda - a + b e^{-\lambda\tau}$ satisfies $f(0) = b - a < 0$ and $\lim_{\lambda \to +\infty} f(\lambda) = +\infty$, so the rest state $T = 0$ has a positive real root and is unstable for every $\tau > 0$; linearizing instead about the symmetric equilibria $T_\pm$ replaces $a$ with $a - 3c T_\pm^2 = 3b - 2a$, which undergoes the analogous Hopf bifurcation when $b < a < 2b$ (so that $|3b - 2a| < b$).

## Depends on

- [Bjerknes positive ocean–atmosphere feedback in the equatorial Pacific](bjerknes-positive-ocean-atmosphere-feedback.md)
- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Proof depends on

- [Bjerknes positive ocean–atmosphere feedback in the equatorial Pacific](bjerknes-positive-ocean-atmosphere-feedback.md)

## Sources

- M. J. Suarez and P. S. Schopf, *A delayed action oscillator for ENSO*, J. Atmos. Sci. 45(21) (1988), 3283–3287, [DOI:10.1175/1520-0469(1988)045<3283:ADAOFE>2.0.CO;2](https://doi.org/10.1175/1520-0469(1988)045<3283:ADAOFE>2.0.CO;2).
- H. A. Dijkstra, *Nonlinear Physical Oceanography*, 2nd ed., Springer (2005), Section 7.5, [DOI:10.1007/1-4020-2263-8](https://doi.org/10.1007/1-4020-2263-8).
- J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*, Springer (1993), Appendix A.5, [DOI:10.1007/978-1-4612-4342-7](https://doi.org/10.1007/978-1-4612-4342-7).
