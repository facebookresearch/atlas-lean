# Poisson mass bounds from centered interval masses

Let $\mu$ be a positive Borel measure on $\mathbb R$, fix $x\in\mathbb R$, and put $I_r=(x-r,x+r)$, $\delta>0$ and $y>0$. A lower bound $\mu(I_r)/(2r)\ge c$ for every $0<r\le\delta$, with $0\le c<\infty$, gives the left inequality below. An upper bound $\mu(I_r)/(2r)\le C$ for those radii, with $0\le C<\infty$, gives the right inequality. Each implication needs only its own hypothesis:

$$2c\arctan(\delta/y)\ \le\ \int_{I_\delta}\frac{y}{(t-x)^2+y^2}\,d\mu(t)\ \le\ 2C\arctan(\delta/y).$$

The lower estimate uses only the lower mass bound, and the upper estimate only the upper mass bound. These are estimates for the local integral; neither the rest of the line nor the linear term of $F$ is included.

## Depends on

- [Symmetric interval densities for a Herglotz measure](symmetric-interval-densities-for-a-herglotz-measure.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): write $K_y(s)=y/(s^2+y^2)$ and integrate $-K_y^{\prime}(s)$ over $|t-x|<s<\delta$ in either order.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the term from the upper radius and the integral of $-sK_y^{\prime}(s)$ together equal $\arctan(\delta/y)$. In particular, $\delta K_y(\delta)+\int_0^\delta -sK_y'(s)\,ds=\int_0^\delta K_y(s)\,ds=\arctan(\delta/y)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, proof of Theorem 3.26 following (3.109), pp. 125–126, triangle integral and local arctangent bounds on p. 126.
