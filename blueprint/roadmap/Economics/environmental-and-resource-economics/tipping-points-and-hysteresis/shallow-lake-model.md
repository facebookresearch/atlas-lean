# The shallow lake model

In the shallow lake model of Mäler, Xepapadeas and de Zeeuw, the phosphorus stock in the algae of a lake, in normalized units $x(t) \ge 0$, evolves with the phosphorus loading $a(t) \ge 0$ by

$$
\dot x(t) = a(t) - b\,x(t) + \frac{x(t)^2}{x(t)^2 + 1}, \qquad x(0) = x_0,
$$

where $b > 0$ combines the loss rate (sedimentation, outflow, sequestration) with the internal recycling of phosphorus. This is a rescaling of $\dot P = L - sP + rP^2/(P^2 + m^2)$, with $x = P/m$, $a = L/r$, $b = sm/r$ and time measured in units of $m/r$: for $\tau = rt/m$, $dx/d\tau = (1/r)\, dP/dt = L/r - (sm/r)\,x + x^2/(x^2 + 1)$.

The lake is shared by $n$ communities. Community $i$ chooses its loading $a_i \ge 0$, total loading is $a = \sum_{i=1}^n a_i$, and community $i$'s welfare flow is $\ln a_i - c x^2$ with $c > 0$: the logarithmic term values the lake as a waste sink, for instance for agriculture, and $-cx^2$ the loss of ecological services. In the static problem the stock is at its steady state for the chosen constant loadings, $a - bx + x^2/(x^2 + 1) = 0$. In the dynamic problem community $i$'s objective is $W_i = \int_0^\infty e^{-\rho t}\big[\ln a_i(t) - c\,x(t)^2\big]\,dt$, with $\rho > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- K.-G. Mäler, A. Xepapadeas and A. de Zeeuw, "The economics of shallow lakes", *Environmental and Resource Economics* 26(4):603–624, 2003, <https://doi.org/10.1023/B:EARE.0000007351.99227.42>; published version (repository scan of the journal article), read from page images: Section 2, equations (1)–(2); Section 3, the welfare function and problems (3) and (5); Section 4, equation (7).
