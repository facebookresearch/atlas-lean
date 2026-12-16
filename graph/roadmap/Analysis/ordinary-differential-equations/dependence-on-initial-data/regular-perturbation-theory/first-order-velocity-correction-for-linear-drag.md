# First-order velocity correction for linear drag

Fix $g>0$. Let $v$ solve $v'=-\varepsilon v-g$, $v(0)=0$, for $\varepsilon\ge0$. At each fixed $t\ge0$ its expansion as $\varepsilon\downarrow0$ is

$$
v(t,\varepsilon)=-gt+\frac{g t^2}{2}\,\varepsilon+o(\varepsilon).
$$

This approximation is for fixed time; it is not uniform for all $t\ge0$.

## Depends on

- [Solution map with an external parameter](solution-map-with-an-external-parameter.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md): expand the exponential through second order at each fixed time.
- [Duhamel's formula (variation of constants)](../../duhamel-variation-of-constants.md): for $\varepsilon>0$ the global solution is $g(e^{-\varepsilon t}-1)/\varepsilon$, with $-gt$ at $\varepsilon=0$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=60), AMS Graduate Studies in Mathematics 140, author's preliminary version, §2.5, p. 49, falling-body example between (2.58) and Theorem 2.12.
