# Poisson mass bounds from centered interval masses

For $x\in\mathbb R$, put $I_r=(x-r,x+r)$ and fix $\delta>0$. Suppose the representing measure satisfies $c\le \mu(I_r)/(2r)\le C$ for all $0<r\le\delta$, with $0\le c\le C<\infty$. For every height $y>0$ the part of the Poisson integral over $I_\delta$ satisfies

$$2c\arctan(\delta/y)\ \le\ \int_{I_\delta}\frac{y}{(t-x)^2+y^2}\,d\mu(t)\ \le\ 2C\arctan(\delta/y).$$

The lower estimate uses only the lower mass bound, and the upper estimate only the upper mass bound. These are estimates for the local integral; neither the rest of the line nor the linear term of $F$ is included.

## Depends on

- [Symmetric interval densities for a Herglotz measure](symmetric-interval-densities-for-a-herglotz-measure.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): write $K_y(s)=y/(s^2+y^2)$ and integrate $-K_y^{\prime}(s)$ over $|t-x|<s<\delta$ in either order.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the term from the upper radius and the integral of $-sK_y^{\prime}(s)$ together equal $\arctan(\delta/y)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, proof of Theorem 3.26 following (3.109), pp. 125–126, triangle integral and local arctangent bounds on p. 126.
