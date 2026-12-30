# Representation by reflected kernels for solutions continuous up to the endpoint

Let $k>0$ and $\sigma<T$. Let $v$ be a continuous function on $[0,\infty)\times[\sigma,T]$ with continuous derivatives $v_t,v_x,v_{xx}$ for $x>0$, $\sigma<t\le T$ (at $t=T$ from the left), such that $v_t=kv_{xx}$ there, and suppose that for every $\varepsilon>0$ there is $C_\varepsilon$ with $|v(x,t)|\le C_\varepsilon e^{\varepsilon x^2}$. Let $G_D,G_N$ be the [reflected heat kernels](reflected-heat-kernels-on-the-positive-half-line.md). Then for $x>0$ and $\sigma<t\le T$,

$$
v(x,t)=\int_0^\infty G_D(x,y,t-\sigma)\,v(y,\sigma)\,dy+k\int_\sigma^t\partial_yG_D(x,0,t-\tau)\,v(0,\tau)\,d\tau .
$$

If moreover the one-sided derivative $v_x(0,t)$ exists for every $t\in(\sigma,T]$ and equals $q(t)$ for a continuous function $q$ on $[\sigma,T]$, then

$$
v(x,t)=\int_0^\infty G_N(x,y,t-\sigma)\,v(y,\sigma)\,dy-k\int_\sigma^tG_N(x,0,t-\tau)\,q(\tau)\,d\tau .
$$

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md), for the growth condition
- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Reflected heat convolution of initial data on a half-line](reflected-convolution-of-initial-data.md), for the first terms on the right sides
- [Boundary limits of the endpoint integrals for heat flow on a half-line](boundary-limits-of-heat-layer-integrals.md), for the second terms
- [The Dirichlet kernel formula for constant data on a half-line](dirichlet-formula-for-constant-data.md), for the reduction of the first formula to the case $v(0,\sigma)=0$
- [Uniqueness for heat flow on a half-line with an endpoint condition](uniqueness-for-half-line-heat-flow-with-endpoint-conditions.md)

## Expansion

The terms on the right sides have pages of their own. Compare the two formulas with (3.2.11)–(3.2.15) of the text cited below, where the hypotheses on the solution are different.

Open: the counterpart for a finite interval, with prescribed values or derivatives that are not zero at both endpoints.

## Related topics

- [Reflected heat kernels for three interval boundary pairs](../reflected-heat-kernels-for-three-interval-boundary-pairs.md), for finite intervals with homogeneous endpoint conditions only

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=119), University of Toronto APM346, snapshot of 7 June 2021, §3.2.2, (3.2.11)–(3.2.15) and Remark 3.2.1(d), pp. 108–109: background, for the reflected kernels and the formulas on the half-line.
- The statement in this form and its proof are derived here.
