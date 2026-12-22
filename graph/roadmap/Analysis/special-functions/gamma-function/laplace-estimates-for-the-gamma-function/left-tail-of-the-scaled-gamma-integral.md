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

## Proof depends on

None.

## Expansion

- Prove that, for real $t>0$ and $0<\varepsilon<1/2$, integration by parts with $u\,\Phi'(u)=u-1$ gives
  $\int_\varepsilon^{1/2}e^{-t\Phi(u)}\,\frac{du}{u}=-\frac1t\Bigl[\frac{e^{-t\Phi(u)}}{u-1}\Bigr]_{u=\varepsilon}^{u=1/2}-\frac1t\int_\varepsilon^{1/2}\frac{e^{-t\Phi(u)}}{(u-1)^2}\,du$
  (Romik, 2020, §17.4, proof of Theorem 39, p. 70).
- Prove that the endpoint term at $u=\varepsilon$ tends to $0$ as $\varepsilon\downarrow0$ (stated without proof in Romik, 2020, §17.4, proof of Theorem 39, p. 70).

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=73), MAT 205A, revision of May 14, 2020, §17.4, proof of Theorem 39, lower-endpoint integration by parts and the estimate for the first tail, printed p. 70; the split is on p. 68.
