# Left tail of the scaled gamma integral

For $u>0$ set $\Phi(u)=u-1-\log u$. For real $t>0$, let

$$
L(t)=\int_0^{1/2}e^{-t\Phi(u)}\,\frac{du}{u},
$$

where the lower endpoint means the limit of the integral from $\varepsilon$ as $\varepsilon\downarrow0$. Then

$$
L(t)=\frac{2}{t}e^{-t\Phi(1/2)}-\frac1t\int_0^{1/2}\frac{e^{-t\Phi(u)}}{(u-1)^2}\,du.
$$

In particular $L(t)=O(t^{-1})$ as $t\to+\infty$: $tL(t)$ is bounded for all sufficiently large $t$.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the displayed integrals use the real parameter.
- [Real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the real logarithm is taken only at positive arguments.

## Expansion

Attach the truncated integration-by-parts identity and its vanishing endpoint term as the lower cutoff tends to zero, used in §17.4, proof of Theorem 39, p. 70.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=73), MAT 205A, revision of May 14, 2020, §17.4, proof of Theorem 39, lower-endpoint integration by parts and the estimate for the first tail, printed p. 70; the split is on p. 68.
