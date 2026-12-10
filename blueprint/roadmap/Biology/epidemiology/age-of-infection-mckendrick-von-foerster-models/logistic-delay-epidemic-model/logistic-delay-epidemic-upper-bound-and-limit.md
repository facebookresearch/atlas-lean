# Logistic delay epidemic: upper bound and limit

This page concerns positive solutions of the scaled logistic delay epidemic equation with a positive initial history. It asks how large such a solution can become and which value a limit at large times can take.

**Model.** Let $F(t)$ be the infected fraction ("level of infectiousness") with infection rate $\beta>0$ and a recovery term proportional to the infected level a fixed infectious period $\tau>0$ earlier, with rate $\gamma>0$:

$$F'(t) = F(t)\big\{\beta[1-F(t)] - \gamma F(t-\tau)\big\}, \qquad F = \Phi \text{ on } [-\tau,0].$$

Let $F_\infty = \beta/(\beta+\gamma)$. In units of $\tau$ and with $f = F/F_\infty$,

$$f'(t) = \tilde\beta f(t)\big\{1 - \beta^* f(t) - \gamma^* f(t-1)\big\},\qquad \tilde\beta = \beta\tau,\ \beta^* = \tfrac{\beta}{\beta+\gamma},\ \gamma^* = \tfrac{\gamma}{\beta+\gamma},$$

with continuous, positive initial history $\phi$ on $[-1,0]$ (that is, $f = \phi$ there, where $\phi(t) = \Phi(\tau t)/F_\infty$). Write $f_0 = f(0) = \phi(0)$ for the initial level.

**Theorem.** The solution satisfies

$$0 < f(t) < \frac{f_0}{\beta^* f_0 + (1-\beta^* f_0)e^{-\tilde\beta t}},\qquad t > 0,$$

so it is bounded (by about $1/\beta^*$ for large $t$); if $\lim_{t\to\infty} f(t)$ exists it equals $1$.

## Expansion

Writing $g = 1/f$ turns the equation into a Bernoulli-type linear delay equation for $g$. Dropping the nonnegative delayed recovery term yields a logistic comparison equation and hence the upper bound.

## Sources

- Niko Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, <https://doi.org/10.1007/s13370-025-01318-5>; numbering as in arXiv:2206.03133: Theorem 4.2.
