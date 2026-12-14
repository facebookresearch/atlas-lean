# Uniform local remainder for the parameter expansion

Let $y(t,\varepsilon)$ solve $y'=f(t,y,\varepsilon)$ with initial data $(t_0,x_0)$ fixed as the scalar parameter varies near $\varepsilon_0$. Suppose $f$ is $C^{k+1}$, $k\ge1$, near $(t_0,x_0,\varepsilon_0)$. On a sufficiently small common time interval $I$ about $t_0$, the remainder after order $k$ obeys

$$
\left\|y(t,\varepsilon_0+h)-\sum_{j=0}^k\frac{h^j}{j!}\,\partial_\varepsilon^j y(t,\varepsilon_0)\right\|\le C|h|^{k+1}
$$

for all $t\in I$ and all sufficiently small $|h|$, with one $C$ independent of $t$ and $h$.

## Depends on

- [Solution map with an external parameter](solution-map-with-an-external-parameter.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Joint smoothness in the times, initial state and parameter](joint-smoothness-in-time-data-and-parameters.md)
- [Parameter Taylor expansion from coefficient equations](parameter-taylor-expansion-from-coefficient-equations.md)
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md): apply the scalar estimate to the individual components.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): choose a smaller closed time–parameter rectangle inside the smoothness neighborhood.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the norm of the continuous parameter derivative of order $k+1$ is bounded on that rectangle.

## Expansion

Apply the componentwise Taylor bounds with the same derivative bound throughout a smaller time–parameter rectangle to obtain the uniform estimate following (2.62), §2.5, p. 50.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=61), AMS Graduate Studies in Mathematics 140, author's preliminary version, §2.5, pp. 49–50, Theorem 2.12, uniform remainder assertion and proof following (2.62); the common local neighborhood is supplied by Theorem 2.11, pp. 47–48.
