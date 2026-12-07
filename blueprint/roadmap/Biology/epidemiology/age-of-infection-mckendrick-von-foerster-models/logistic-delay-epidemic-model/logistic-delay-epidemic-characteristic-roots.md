# Logistic delay epidemic: characteristic roots

This page concerns the characteristic function of the logistic delay epidemic equation linearized at its equilibrium $f = 1$. It asks where the complex zeros of this function lie and what form they take, because these zeros govern the oscillatory modes of the linearized dynamics.

**Model.** Let $F(t)$ be the infected fraction ("level of infectiousness") with infection rate $\beta>0$ and a recovery term proportional to the infected level a fixed infectious period $\tau>0$ earlier, with rate $\gamma>0$:

$$F'(t) = F(t)\big\{\beta[1-F(t)] - \gamma F(t-\tau)\big\}, \qquad F = \Phi \text{ on } [-\tau,0].$$

Let $F_\infty = \beta/(\beta+\gamma)$. In units of $\tau$ and with $f = F/F_\infty$,

$$f'(t) = \tilde\beta f(t)\big\{1 - \beta^* f(t) - \gamma^* f(t-1)\big\},\qquad \tilde\beta = \beta\tau,\ \beta^* = \tfrac{\beta}{\beta+\gamma},\ \gamma^* = \tfrac{\gamma}{\beta+\gamma}.$$

**Linearization.** Linearizing at $f = 1$, the deviation $\varepsilon = f - 1$ satisfies $\varepsilon'(t) + b\,\varepsilon(t) + c\,\varepsilon(t-1) = 0$. Its characteristic function is $h(s) = s + b\,[1 + \rho e^{-s}]$ for complex $s$, with $b = \tilde\beta\beta^*$, $\rho = \gamma/\beta$ and $c = \rho b$ ($= \tilde\beta\gamma^*$). Let $B = \rho b e^{b}$ ($= c\,e^{b}$), and assume $B > 1$ (the source's standing assumption (6.5), under which its Theorem 6.1 is stated).

Let $x_M$ be the unique real $x > -b$ with $c\,e^{-x} = x + b$, and for $x \le x_M$ let $k(x) = \sqrt{c^2e^{-2x} - (x+b)^2} \ge 0$. The zeros of $h$ off the real axis lie on the curve $s = x \pm i\,k(x)$, which meets the real axis at $x_M$.

**Theorem.** Under the assumption $B > 1$:

1. all zeros of $h$ are simple;
2. all zeros lie to the left of some vertical line $\operatorname{Re} s = p$;
3. If $B > 1$ there is a decreasing unbounded sequence of real parts $x_n$ with complex zeros $s_n = x_n \pm i\,k(x_n)$, which produce oscillatory (undulating) modes.

## Expansion

The delay term is what makes the dynamics oscillatory. The linearized equation $\varepsilon' = -b(\varepsilon(t) + \rho\,\varepsilon(t-1))$ is the classical Hayes-type equation, whose infinitely many complex characteristic roots are located along the curve $k(x)$ obtained by separating real and imaginary parts of $h(x+iy)=0$. This gives estimates such as $\log\frac{e^{-(b+1)}}{(n+1)\pi} < x_n < \log\frac{c}{n\pi}$ for the higher roots.

## Sources

- Niko Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, <https://doi.org/10.1007/s13370-025-01318-5>; numbering as in arXiv:2206.03133: Theorem 6.1.
