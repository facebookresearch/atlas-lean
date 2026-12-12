# Schnell-Mendoza theorem: closed-form Michaelis-Menten progress curve via the Lambert W function

The Michaelis-Menten rate equation for substrate depletion has an explicit solution through the principal branch of the Lambert W function, giving the whole progress curve in closed form.

Let $V>0$ be the limiting rate and $K_M>0$ the Michaelis constant, and let $s:[0,\infty)\to(0,\infty)$ solve the quasi-steady-state equation $s'(t)=-Vs(t)/(K_M+s(t))$ with $s(0)=s_0>0$. Let $W_0$ denote the principal branch of the Lambert W function, the inverse of $w\mapsto we^w$ on $[-1,\infty)$.

**Theorem (Schnell and Mendoza, 1997).** Under the hypotheses above, the unique solution is given for all $t\ge0$ by:

$$
s(t)=K_M\,W_0\!\Bigl(\frac{s_0}{K_M}\exp\Bigl(\frac{s_0-Vt}{K_M}\Bigr)\Bigr).
$$

The argument of $W_0$ is positive, so $W_0$ is evaluated on $(0,\infty)$ where it is increasing; consequently $s$ decreases to $0$, with $s(t)\sim s_0e^{s_0/K_M}e^{-Vt/K_M}$ as $t\to\infty$ and $s(t)\approx s_0-Vt$ while $s\gg K_M$.

## Depends on

None.

## Proof depends on

- [`W₀` inverts the Lambert map on `(-1, ∞)`](../../../../Analysis/special-functions/elementary-transcendental-functions/lambert-w-function/lambert-w-lambert-map.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Michaelis-Menten reduction and the implicit integrated rate law $K_M\log(s_0/s)+s_0-s=Vt$.
2. Lambert W function, its principal branch and monotonicity on $(0,\infty)$.
3. Solving the integrated law for $s(t)$ and verifying the differential equation.
4. Asymptotics for small and large substrate and the product curve $p(t)=s_0-s(t)$.

## Sources

- [S. Schnell and C. Mendoza, *Closed form solution for time-dependent enzyme kinetics*, Journal of Theoretical Biology 187(2) (1997), 207-212.](https://doi.org/10.1006/jtbi.1997.0425)
