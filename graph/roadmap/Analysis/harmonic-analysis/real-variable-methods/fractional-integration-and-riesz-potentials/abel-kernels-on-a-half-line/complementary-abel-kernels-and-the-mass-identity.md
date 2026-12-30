# Complementary Abel kernels integrate to a beta constant, and the mass identity

Let $0<\beta<1$ and $B_\beta=\int_0^1v^{\beta-1}(1-v)^{-\beta}\,dv$, a finite positive number. For all real $u<t$,

$$
\int_u^t(t-s)^{-\beta}(s-u)^{\beta-1}\,ds=\int_u^t(t-s)^{\beta-1}(s-u)^{-\beta}\,ds=B_\beta .
$$

For a rate $j$ on $[0,\infty)$, integrable on bounded intervals, write $Y_j(t)=\int_0^t(t-s)^{\beta-1}j(s)\,ds$ for the Abel response at $t\ge0$, wherever the integral converges absolutely. Let $T>0$ and let $j$ be integrable on $(0,T)$. Then $Y_j(s)$ converges absolutely for almost every $s\in(0,T)$, the function $s\mapsto(t-s)^{-\beta}Y_j(s)$ is integrable on $(0,t)$ for every $t\in(0,T]$, and

$$
\int_0^tj(s)\,ds=\frac1{B_\beta}\int_0^t(t-s)^{-\beta}Y_j(s)\,ds\qquad(0\le t\le T),
$$

both sides being $0$ at $t=0$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [The beta integral in terms of the gamma function](../../../../special-functions/gamma-function/gamma-beta-relation.md)

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md): the affine substitution $s=u+v(t-u)$, $v\in(0,1)$, in the nonnegative kernel integral.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): exchanges the order for $|j|$, proving absolute convergence.
- [A nonnegative function with finite integral is finite almost everywhere](../../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md): the weighted absolute integral is finite, so $Y_j$ converges absolutely almost everywhere.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchanges the order for $j$ on the triangle $0<u<s<t$.

## Expansion

- Formalize the identities, derived here.

## Sources

- Derived here.
