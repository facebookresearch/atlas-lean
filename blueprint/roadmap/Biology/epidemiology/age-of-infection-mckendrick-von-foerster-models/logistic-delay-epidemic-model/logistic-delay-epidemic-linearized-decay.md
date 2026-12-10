# Logistic delay epidemic: linearized decay

This page concerns the linearization of the scaled logistic delay epidemic equation at its equilibrium $f = 1$. It asks when the solutions of this linear delay equation decay to zero, in terms of its rightmost characteristic root and its delay coefficient.

**Model.** Let $F(t)$ be the infected fraction ("level of infectiousness") with infection rate $\beta>0$ and a recovery term proportional to the infected level a fixed infectious period $\tau>0$ earlier, with rate $\gamma>0$:

$$F'(t) = F(t)\big\{\beta[1-F(t)] - \gamma F(t-\tau)\big\}, \qquad F = \Phi \text{ on } [-\tau,0].$$

Let $F_\infty = \beta/(\beta+\gamma)$. In units of $\tau$ and with $f = F/F_\infty$,

$$f'(t) = \tilde\beta f(t)\big\{1 - \beta^* f(t) - \gamma^* f(t-1)\big\},\qquad \tilde\beta = \beta\tau,\ \beta^* = \tfrac{\beta}{\beta+\gamma},\ \gamma^* = \tfrac{\gamma}{\beta+\gamma}.$$

**Linearization.** Linearizing at $f = 1$ gives, for the deviation $\varepsilon = f - 1$, the linearized equation $\varepsilon'(t) + b\,\varepsilon(t) + c\,\varepsilon(t-1) = 0$ with a continuous initial history on $[-1,0]$, where $b = \tilde\beta\beta^*$, $\rho = \gamma/\beta$ and $c = \rho b$. Its characteristic function is $h(s) = s + b\,[1 + \rho e^{-s}]$ for complex $s$. Let $B = \rho b e^{b}$, and assume $B > 1$ (the source's standing assumption (6.5)). Let $x_0$ be the largest real part of the zeros of $h$ (the rightmost real part).

**Theorem.** If the rightmost real part $x_0$ is negative and $c = \rho b$ ($= \tilde\beta\gamma^*$, so that $B = c\,e^{b}$) satisfies $c < \pi$, solutions of the linearized equation decay to $0$ uniformly and exponentially.

## Sources

- Niko Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, <https://doi.org/10.1007/s13370-025-01318-5>; numbering as in arXiv:2206.03133: Corollary 8.1.
