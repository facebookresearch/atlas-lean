# Duhamel data for a PDE of higher order in time

Let $m\ge1$ and consider a linear differential operator on a spatial open set with time $0\le t\le T$, written as

$$P=\partial_t^m+\sum_{j=0}^{m-1}L_j(t,x,\partial_x)\partial_t^j,$$

where each $L_j$ differentiates only in space. Suppose that for each starting time $s$ a homogeneous solution $U(t,s,x)$ is given for $s\le t$. Assume smooth coefficients, source $f$, and a jointly smooth family up to the time diagonal. With $s$ held fixed in the following derivatives, prescribe

$$\partial_t^j U(s,s,x)=0\quad(0\le j<m-1),\qquad \partial_t^{m-1}U(s,s,x)=f(s,x).$$

Then $u(t,x)=\int_0^t U(t,s,x)\,ds$ satisfies $Pu=f$ and $\partial_t^j u(0,x)=0$ for $0\le j<m$. Only the highest initial datum of each homogeneous solution carries the source. This asserts the superposition formula when the homogeneous family is available, not existence of that family for arbitrary equations.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness up to the time diagonal can be read as local smooth extendibility there; only values with starting time at most the observation time are used.
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): the observation-time derivatives keep the starting time and spatial point fixed.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the integral runs from the fixed initial time to the observation time.

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

A good expansion links:

- a page defining a linear differential operator in the spatial variables with smooth coefficients, $\sum_{|\alpha|\le N}a_\alpha(t,x)\partial_x^\alpha$;
- a page on differentiating $\int_0^t g(t,s)\,ds$ when both the upper endpoint and the integrand depend on $t$, with the endpoint term $g(t,t)$ (Ivrii, §2.5.2, (2.5.10), p. 63).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=71), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.5.2, (2.5.5)–(2.5.8), pp. 61–62, for the construction the page uses: a homogeneous solution launched at each time $s$ with data at $t=s$ carrying the source, superposed by integrating in $s$. Remark 2.5.2(b), p. 63, for the class of linear equations of order $m$ in time in which the highest time derivative appears only as $\partial_t^m$. The main result is derived here.
