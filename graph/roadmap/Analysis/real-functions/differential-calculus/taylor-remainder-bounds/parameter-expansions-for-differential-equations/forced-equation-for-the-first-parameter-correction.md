# Forced equation for the first parameter correction

Consider $y'=f(t,y,\varepsilon)$ with real scalar parameter near $0$, $f$ continuously differentiable, and $y(t_0)=x_0$ independent of $\varepsilon$. Let $y_0(t)=\phi(t,t_0,x_0,0)$, so that $y'_0(t)=f(t,y_0(t),0)$. The first correction $y_1(t)=\partial_\varepsilon\phi(t,t_0,x_0,0)$ satisfies

$$
y_1'(t)=D_x f(t,y_0(t),0)\,y_1(t)+\partial_\varepsilon f(t,y_0(t),0),\qquad y_1(t_0)=0.
$$

For each fixed time in the common local interval, $\phi(t,t_0,x_0,\varepsilon)=y_0(t)+\varepsilon y_1(t)+o(|\varepsilon|)$ as $\varepsilon\to0$.

## Depends on

- [Solution map with an external parameter](solution-map-with-an-external-parameter.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Joint smoothness in the times, initial state and parameter](joint-smoothness-in-time-data-and-parameters.md)
- [Taylor's theorem with little-o remainder in several variables](../../../multivariable-calculus/taylor-is-little-o-multivariable.md)

## Expansion

Attach the commutation of time and parameter differentiation for the solution, using (2.51) with the parameter adjoined as a constant state, and the chain rule giving the forced equation with zero initial value in (2.58) (§§2.4–2.5, pp. 46–48).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=59), AMS Graduate Studies in Mathematics 140, §2.5, pp. 48–49, (2.55)–(2.58) and the coefficient comparison following them.

## Related topics

- [The derivative solves the variational equation](../../../../ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
