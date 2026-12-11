# Endpoint domain of the associated Legendre operator

For an integer $m\ge0$, consider the separated angular operator of order $m$ on $L^2((-1,1),dx)$. Put $p(x)=1-x^2$. In the coordinate $x=\cos\theta$ its differential expression from the angular equation is

$$\tau_m f=-(pf')'+\frac{m^2}{p}f.$$

Let $D_{\max,m}$ consist of the square-integrable functions with representatives for which $f$ and $pf'$ are locally absolutely continuous and $\tau_m f\in L^2((-1,1),dx)$. At $m=0$ both endpoints are limit circle; at each $m\ge1$ both are limit point. Here limit circle means that at zero energy all solutions are square integrable near the endpoint, and limit point means that not all are.

The angular realization $A_m f=\tau_m f$ is self-adjoint on the following domain:

- For $m=0$, take those $f\in D_{\max,0}$ for which $\lim_{x\downarrow-1}p(x)f'(x)=\lim_{x\uparrow1}p(x)f'(x)=0$.
- For $m\ge1$, take all of $D_{\max,m}$; there is no additional boundary condition at either end.

The zero-order conditions specify this realization, not every self-adjoint extension of the zero-order expression.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality with the adjoint domain.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): square integrability uses Lebesgue measure in the cosine coordinate.
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): local absolute continuity is imposed on compact subintervals of the open interval.

## Proof depends on

- [Integrability of the logarithmic moments](../../special-functions/gamma-function/series-and-integrals-for-the-digamma-function/integrable-on-log-pow-mul-exp-neg.md): at order zero the independent solutions $1$ and $\operatorname{arctanh}x$ have at worst logarithmic growth at either endpoint. A squared logarithm is locally integrable there: on $(0,1)$ the exponential weight in the order-two log moment is bounded below.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the endpoint test with the constant zero-order solution uses its modified Wronskian $W(1,f)=pf\,^{\prime}$; integrating $1/p$ gives the second, logarithmic solution.

## Expansion

Attach the square-integrability version of the Weyl alternative at each endpoint and the theorem making the selected separated Wronskian conditions self-adjoint (Teschl, §9.2, Theorems 9.9 and 9.6, pp. 227 and 223), and, for the limit-point case $m\ge1$, the zero-energy solutions $\bigl((1+x)/(1-x)\bigr)^{\pm m/2}$ with the non-integrability of $(1\mp x)^{-m}$ near $\pm1$ (endpoint discussion after (10.34), p. 262).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=274), AMS Graduate Studies in Mathematics 157 (2014), §10.3, polar equation and coordinate change (10.27)–(10.28), endpoint discussion following (10.34), domain (10.35) and the self-adjointness clause of Theorem 10.7, pp. 262–263. For the maximal domain see §9.1, (9.3), p. 218; for separated boundary tests and square integrability see §9.2, Theorems 9.6 and 9.9, pp. 223 and 227.
