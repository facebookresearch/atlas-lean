# Abel inversion of a continuous nondecreasing response with zero initial value

Let $0<\beta<1$, $B_\beta=\int_0^1v^{\beta-1}(1-v)^{-\beta}\,dv$, a finite positive number, and $T>0$. For a rate $j$ on $[0,\infty)$, integrable on bounded intervals, write $Y_j(t)=\int_0^t(t-s)^{\beta-1}j(s)\,ds$ for the Abel response at $t\ge0$, wherever the integral converges absolutely. Let $V\colon[0,T]\to\mathbb R$ be continuous and nondecreasing with $V(0)=0$, and let $\mu_V$ be its Stieltjes measure on $[0,T]$, with $\mu_V((a,b])=V(b)-V(a)$: a finite nonnegative Borel measure with no atoms. Put

$$
\tilde j_V(t)=\frac1{B_\beta}\int_{[0,t)}(t-s)^{-\beta}\,d\mu_V(s)\in[0,\infty]\qquad(0<t\le T),
$$

and let $j_V(t)=\tilde j_V(t)$ where this is finite, $j_V(t)=0$ where it is infinite and for $t\notin(0,T]$. Then $\tilde j_V$ is measurable with finite integral over $(0,T)$, so it is finite almost everywhere and $j_V=\tilde j_V$ almost everywhere; $j_V$ is a real, nonnegative, integrable rate, and $Y_{j_V}(t)=V(t)$ for every $t\in[0,T]$. Moreover $j\mapsto Y_j$ is injective on integrable rates: if $j$ is integrable on $(0,T)$ and $Y_j(t)=0$ for almost every $t\in(0,T)$, then $j=0$ almost everywhere on $(0,T)$. Hence $j_V$ is, up to equality almost everywhere, the only integrable rate on $(0,T)$ with $Y_j=V$ almost everywhere.

## Depends on

- [The Borel measure induced by a monotone right-continuous function](../../../../../MeasureTheory/measures/regular-measures/the-measure-associated-to-a-stieltjes-function/the-borel-measure-induced-by-a-monotone-right-co.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [The beta integral in terms of the gamma function](../../../../special-functions/gamma-function/gamma-beta-relation.md)

## Proof depends on

- [Complementary Abel kernels integrate to a beta constant, and the mass identity](complementary-abel-kernels-and-the-mass-identity.md): the complementary kernel identity and the mass identity.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): exchanges the $\mu_V$ and Lebesgue integrals of nonnegative functions, for $Y_{j_V}$ and for $\int j_V$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $\int_s^T(t-s)^{-\beta}dt=(T-s)^{1-\beta}/(1-\beta)$.
- [A nonnegative function with finite integral is finite almost everywhere](../../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md): $\tilde j_V$ has finite integral, so it is finite almost everywhere.
- [Measurability of a parameter-dependent kernel integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md): $t\mapsto\int\mathbf 1_{s<t}(t-s)^{-\beta}\,d\mu_V(s)$ is measurable, the kernel being the constant finite measure $\mu_V$.
- [Almost-everywhere derivative of a Banach-valued interval integral](../../../../real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md): an indefinite integral that vanishes identically has derivative $j=0$ almost everywhere.

## Expansion

- Formalize the inversion and the injectivity, derived here.

## Sources

- Derived here.
