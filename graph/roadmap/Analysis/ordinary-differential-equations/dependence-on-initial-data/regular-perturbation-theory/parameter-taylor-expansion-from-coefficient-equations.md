# Parameter Taylor expansion from coefficient equations

Let $k\ge1$, let $\Lambda\subseteq\mathbb R$ be an open interval and let $f:U\times\Lambda\to\mathbb R^n$ be $C^k$ on the open time-state domain $U$ times $\Lambda$. Fix $(t_0,x_0,\varepsilon_0)\in U\times\Lambda$, and let $y(t,\varepsilon)$ solve $y'=f(t,y,\varepsilon)$ with $y(t_0,\varepsilon)=x_0$. Use a common local time and parameter neighborhood. For $h\to0$ and fixed $t$ in that neighborhood,

$$
y(t,\varepsilon_0+h)=\sum_{j=0}^k\frac{h^j}{j!}\,y_j(t)+o(|h|^k).
$$

The $y_j$ are the parameter derivatives at $\varepsilon_0$, not the derivatives divided by factorials. They are obtained successively from the coefficient fields by

$$
y'_j(t)=F_j(t,y_0(t),\ldots,y_j(t),\varepsilon_0),\qquad
y_0(t_0)=x_0,\quad y_j(t_0)=0\quad(1\le j\le k),
$$

with the differential equation used for each $0\le j\le k$. The little-$o$ assertion means that the norm of the remainder divided by $|h|^k$ tends to zero.

## Depends on

- [Solution map with an external parameter](solution-map-with-an-external-parameter.md)
- [Coefficient fields for repeated parameter differentiation](coefficient-fields-for-parameter-differentiation.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Joint smoothness in the times, initial state and parameter](joint-smoothness-in-time-data-and-parameters.md)
- [Taylor's theorem with little-o remainder in several variables](../../../real-functions/multivariable-calculus/taylor-is-little-o-multivariable.md)

## Expansion

Attach the identification of the time derivatives of the parameter coefficients by (2.51) on the augmented system and Teschl’s comparison of coefficients in (2.60)–(2.62) (§§2.4–2.5, pp. 46–50).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=60), AMS Graduate Studies in Mathematics 140, author's preliminary version, §2.5, pp. 49–50, Theorem 2.12, (2.59)–(2.62) and the coefficient-comparison proof.
