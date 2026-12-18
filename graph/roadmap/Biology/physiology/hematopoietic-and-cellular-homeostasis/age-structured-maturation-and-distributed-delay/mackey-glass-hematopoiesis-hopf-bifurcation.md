# Mackey–Glass delay-differential hematopoiesis bifurcation

This node covers the delay-differential model of hematopoiesis of M. C. Mackey and L. Glass (1977), describing blood-cell production with maturation delay $\tau > 0$ (proposed to account for cyclical neutropenia and periodic chronic myelogenous leukemia). Let $P(t) \ge 0$ denote circulating blood-cell concentration governed by the scalar negative-feedback delay-differential equation

$$
\dot{P}(t) = \frac{\beta\,\theta^n\, P(t - \tau)}{\theta^n + P(t - \tau)^n} - \gamma\, P(t) \qquad (\beta > \gamma > 0,\; \theta > 0,\; n > 0).
$$

The linear analysis is exact. For $\beta > \gamma$ there is a unique positive steady state $P^* = \theta\,(\beta/\gamma - 1)^{1/n}$, whose linearization has the characteristic equation $\lambda + \gamma + B e^{-\lambda \tau} = 0$ with $B = \gamma\bigl(n(1 - \gamma/\beta) - 1\bigr) > -\gamma$. If $B \le \gamma$, every characteristic root has negative real part for every delay $\tau \ge 0$. If $B > \gamma$, the roots stay in the open left half-plane exactly for delays below the critical maturation delay

$$
\tau_c = \frac{\arccos(-\gamma / B)}{\sqrt{B^2 - \gamma^2}},
$$

where the pair $\pm i\sqrt{B^2 - \gamma^2}$ crosses the imaginary axis transversally from left to right; by the Hopf bifurcation theorem for delay equations, nonconstant periodic solutions bifurcate from $P^*$ at $\tau_c$. The rest is numerical: Mackey and Glass report, from numerical integration, stable oscillations beyond $\tau_c$ (consistent with a supercritical Hopf bifurcation) and, for larger $\tau$ and large Hill exponents $n$, period doubling leading to chaos.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Global existence, positivity, and uniqueness of the positive equilibrium $P^* = \theta(\beta/\gamma - 1)^{1/n}$ for the Mackey–Glass DDE when $\beta > \gamma$.
2. Exact characteristic-root analysis of $\lambda + \gamma + B e^{-\lambda \tau} = 0$: delay-independent stability for $B \le \gamma$ and exact critical Hopf delay $\tau_c = \arccos(-\gamma/B)/\sqrt{B^2 - \gamma^2}$ for $B > \gamma$ (Hayes, 1950).
3. Transversality condition $\operatorname{Re}(d\lambda / d\tau)|_{\tau = \tau_c} > 0$ and existence of periodic solutions via the Hopf bifurcation theorem for retarded functional differential equations (Hale and Verduyn Lunel, 1993, §11.1); the direction of the bifurcation and the route to chaos stay numerical findings unless a proof is cited.

## Sources

- M. C. Mackey and L. Glass, "Oscillation and chaos in physiological control systems", *Science* 197 (1977), 287–289.
- L. Glass and M. C. Mackey, "Pathological conditions resulting from instabilities in physiological control systems", *Annals of the New York Academy of Sciences* 316 (1979), 214–235.
- N. D. Hayes, "Roots of the transcendental equation associated with a certain difference-differential equation", *Journal of the London Mathematical Society* 25 (1950), 226–232.
- J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*, Springer, New York, 1993.
