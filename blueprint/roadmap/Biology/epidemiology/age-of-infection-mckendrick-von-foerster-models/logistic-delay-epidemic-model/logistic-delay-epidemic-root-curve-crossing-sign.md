# Logistic delay epidemic: root curve crossing sign

This page concerns the curve in the complex plane on which the non-real characteristic roots of the linearized logistic delay epidemic equation lie. It asks when the point where this curve meets the real axis lies in the right half-plane.

**Model.** Let $F(t)$ be the infected fraction ("level of infectiousness") with infection rate $\beta>0$ and a recovery term proportional to the infected level a fixed infectious period $\tau>0$ earlier, with rate $\gamma>0$:

$$F'(t) = F(t)\big\{\beta[1-F(t)] - \gamma F(t-\tau)\big\}, \qquad F = \Phi \text{ on } [-\tau,0].$$

Let $F_\infty = \beta/(\beta+\gamma)$. In units of $\tau$ and with $f = F/F_\infty$,

$$f'(t) = \tilde\beta f(t)\big\{1 - \beta^* f(t) - \gamma^* f(t-1)\big\},\qquad \tilde\beta = \beta\tau,\ \beta^* = \tfrac{\beta}{\beta+\gamma},\ \gamma^* = \tfrac{\gamma}{\beta+\gamma}.$$

**Linearization.** Linearizing at $f = 1$ gives the characteristic function $h(s) = s + b\,[1 + \rho e^{-s}]$ for complex $s$, with $b = \tilde\beta\beta^*$, $\rho = \gamma/\beta$ and $c = \rho b$ ($= \tilde\beta\gamma^*$). Let $B = \rho b e^{b}$, and assume $B > 1$ (the source's standing assumption (6.5)).

Let $x_M$ be the unique real $x > -b$ with $c\,e^{-x} = x + b$, and for $x \le x_M$ let $k(x) = \sqrt{c^2e^{-2x} - (x+b)^2} \ge 0$. The zeros of $h$ off the real axis lie on the curve $s = x \pm i\,k(x)$, which meets the real axis at $x_M$.

**Proposition.** Under the assumption $B > 1$, $x_M > 0$ iff $\rho > 1$, i.e. $\gamma > \beta$.

## Sources

- Niko Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, <https://doi.org/10.1007/s13370-025-01318-5>; numbering as in arXiv:2206.03133: Proposition 6.2(c).
