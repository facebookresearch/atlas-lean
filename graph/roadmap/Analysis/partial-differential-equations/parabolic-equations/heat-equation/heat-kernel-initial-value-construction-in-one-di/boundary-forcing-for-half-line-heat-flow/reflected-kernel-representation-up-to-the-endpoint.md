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

- [Boundary limits of the endpoint integrals for heat flow on a half-line](boundary-limits-of-heat-layer-integrals.md)
- [Uniqueness for heat flow on a half-line with an endpoint condition](uniqueness-for-half-line-heat-flow-with-endpoint-conditions.md)
- [Initial trace of heat convolution for data of Gaussian growth](../../heat-equation-on-euclidean-space/initial-trace-for-gaussian-growth-data.md)
- [Short-time heat convolution for data of Gaussian growth](../../heat-equation-on-euclidean-space/short-time-heat-convolution-for-gaussian-growth-data.md)
- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md)
- [Gaussian integral](../../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md), for the convolution of the heat kernel with $e^{\varepsilon y^2}$ in the growth bound, and for constant data

## Expansion

A further page can give the same formulas for a finite interval. The proof shows that the right-hand sides have the same initial and endpoint data as $v$ and applies uniqueness.

## Sources

- ATLAS, [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md) and [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md), for the definitions only. The statement and its proof are derived here.
