# Mackey–Glass delay-differential hematopoiesis bifurcation theorem

This node covers the delay-differential hematopoiesis theorem of M. C. Mackey and L. Glass (1977) modeling physiological blood-cell production with maturation delay $\tau > 0$ (accounting for cyclical neutropenia and periodic chronic myelogenous leukemia). Let $P(t) \ge 0$ denote circulating blood-cell concentration governed by the scalar negative-feedback delay-differential equation

$$
\dot{P}(t) = \frac{\beta\,\theta^n\, P(t - \tau)}{\theta^n + P(t - \tau)^n} - \gamma\, P(t) \qquad (\beta > \gamma > 0,\; \theta > 0,\; n > 0).
$$

Mackey and Glass proved that for $\beta > \gamma$ there exists a unique positive steady state $P^* = \theta\,(\beta/\gamma - 1)^{1/n}$, whose linearized characteristic equation $\lambda + \gamma + B e^{-\lambda \tau} = 0$ (with $B = \gamma\bigl(n(1 - \gamma/\beta) - 1\bigr)$) remains strictly stable for all $\tau \ge 0$ whenever $B \le \gamma$, whereas when $B > \gamma$ the equilibrium undergoes an exact supercritical Hopf bifurcation into sustained periodic blood-cell oscillations at the critical maturation delay

$$
\tau_c = \frac{\arccos(-\gamma / B)}{\sqrt{B^2 - \gamma^2}},
$$

followed for larger $\tau$ (and $n \ge 10$) by period-doubling cascades to chaos (later rigorously established in the singular limit $n \to \infty$ via piecewise-constant return maps).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Global existence, positivity, and uniqueness of the positive equilibrium $P^* = \theta(\beta/\gamma - 1)^{1/n}$ for the Mackey–Glass DDE when $\beta > \gamma$.
2. Exact characteristic-root analysis of $\lambda + \gamma + B e^{-\lambda \tau} = 0$: delay-independent stability for $|B| \le \gamma$ and exact critical Hopf delay $\tau_c = \arccos(-\gamma/B)/\sqrt{B^2 - \gamma^2}$ for $B > \gamma$.
3. Transversality condition $\operatorname{Re}(d\lambda / d\tau)|_{\tau = \tau_c} > 0$ proving existence of periodic solutions via the delay-differential Hopf bifurcation theorem (plus rigorous chaos in the $n \to \infty$ step-function limit).

## Sources

- M. C. Mackey and L. Glass, "Oscillation and chaos in physiological control systems", *Science* 197 (1977), 287–289.
- L. Glass and M. C. Mackey, "Pathological conditions resulting from instabilities in physiological control systems", *Annals of the New York Academy of Sciences* 316 (1979), 214–235.
