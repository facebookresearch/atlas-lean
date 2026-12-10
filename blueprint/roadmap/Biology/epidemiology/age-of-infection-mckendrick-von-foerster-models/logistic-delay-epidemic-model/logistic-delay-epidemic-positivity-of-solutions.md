# Logistic delay epidemic: positivity of solutions

This page concerns the initial value problem for the scaled logistic delay epidemic equation, in which recovery depends on the infected level one infectious period earlier. It asks whether the solution exists for all later times and stays positive when the initial history is positive.

**Model.** Let $F(t)$ be the infected fraction ("level of infectiousness") with infection rate $\beta>0$ and a recovery term proportional to the infected level a fixed infectious period $\tau>0$ earlier, with rate $\gamma>0$:

$$F'(t) = F(t)\big\{\beta[1-F(t)] - \gamma F(t-\tau)\big\}, \qquad F = \Phi \text{ on } [-\tau,0].$$

Let $F_\infty = \beta/(\beta+\gamma)$. In units of $\tau$ and with $f = F/F_\infty$,

$$f'(t) = \tilde\beta f(t)\big\{1 - \beta^* f(t) - \gamma^* f(t-1)\big\},\qquad \tilde\beta = \beta\tau,\ \beta^* = \tfrac{\beta}{\beta+\gamma},\ \gamma^* = \tfrac{\gamma}{\beta+\gamma},$$

with continuous, positive initial history $\phi$ on $[-1,0]$ (that is, $f = \phi$ there, where $\phi(t) = \Phi(\tau t)/F_\infty$).

**Theorem.** The solution exists for all $t \ge 0$, is positive there: $f(t) > 0$ for all $t \ge 0$.

## Expansion

Writing $g = 1/f$ turns the equation into a Bernoulli-type linear delay equation for $g$ that can be solved step by step on $[0,1), [1,2), \ldots$ by an integrating factor, which proves positivity.

## Sources

- Niko Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, <https://doi.org/10.1007/s13370-025-01318-5>; numbering as in arXiv:2206.03133: Theorem 4.1.
