# Travel-time ray equation and its first integral for a stratified speed

Let $x_1<x_2$ and consider $C^2$ graphs $y=u(x)$ joining $(x_1,y_1)$ to $(x_2,y_2)$. Let $c(x,y)>0$ be a $C^2$ speed on a neighborhood of the graph. The travel time is

$$T[u]=\int_{x_1}^{x_2}\frac{\sqrt{1+u'(x)^2}}{c(x,u(x))}\,dx.$$

A graph $u$ is stationary under smooth variations fixing the endpoints, that is, $\frac{d}{d\varepsilon}T[u+\varepsilon h]\big|_{\varepsilon=0}=0$ for every smooth $h$ on $[x_1,x_2]$ with $h(x_1)=h(x_2)=0$, if and only if it solves, in the interior,

$$c(x,u)\,u''=(1+u'^2)\bigl(u'c_x(x,u)-c_y(x,u)\bigr).$$

When the speed depends only on height, every such ray satisfies the first integral

$$\frac{1}{c(u)\sqrt{1+u'^2}}=K,\qquad K>0.$$

On each subarc where $u'$ has fixed nonzero sign this gives $u'=\pm\sqrt{1/(K^2c(u)^2)-1}$ with that sign. This is a stationarity condition, not an assertion that every stationary ray minimizes travel time.

## Depends on

- [Variational extremum](../../convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/is-variational-extremum.md)

## Proof depends on

- [Partial derivative of the Lagrangian in position](../../convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/lagrangian-partial-x.md)
- [Euler–Lagrange equation](../../convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/euler-lagrange-equation.md)
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Related topics

- [Refractive snell from stationary](../../../Physics/waves-and-acoustics/geometrical-optics/refractive-snell-from-stationary.md): the related interface problem varies a single crossing point between two regions of constant speed, not a smooth ray in a continuously varying medium.

## Expansion

A good expansion links:

- [Euler–Lagrange equation](../../convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/euler-lagrange-equation.md), applied to the Lagrangian $L(x,y,p)=\sqrt{1+p^2}/c(x,y)$;
- [Partial derivative of the Lagrangian in position](../../convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/lagrangian-partial-x.md) and [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md), for computing the Euler–Lagrange expression of this Lagrangian;
- differentiation under the integral sign over a compact interval, for an integrand and parameter derivative continuous on the rectangle (no page yet);
- the fundamental lemma of the calculus of variations: a continuous $E$ with $\int Eh=0$ for every smooth $h$ vanishing at the endpoints is zero on the open interval (no page yet);
- the first integral of an Euler–Lagrange equation whose Lagrangian does not depend on $x$, here $1/(c(u)\sqrt{1+u'^2})$ constant along a ray (no page yet).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=335), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 10, Problem 3, (4), printed p. 325, for the setting: the travel time of a graph through a planar medium with speed $c(x,y)$, and the case of a speed depending only on $y$; and §10.1, Theorem 10.1.2, (10.1.9), p. 298, for stationarity under variations fixing the endpoints.

- R. S. Heath, *A Treatise on Geometrical Optics*, Cambridge University Press, 1887, Ch. XIII, §§310–311, pp. 333–336, gives the ray equation and its stratified first integral in terms of refractive index. With index proportional to reciprocal speed, horizontal slowness is constant along the ray.
- I. M. Gelfand and S. V. Fomin, *Calculus of Variations*, transl. R. A. Silverman, Prentice-Hall, 1963, Ch. 2, §9, Example 1, pp. 36–37, gives the Euler equation for the travel-time functional.
