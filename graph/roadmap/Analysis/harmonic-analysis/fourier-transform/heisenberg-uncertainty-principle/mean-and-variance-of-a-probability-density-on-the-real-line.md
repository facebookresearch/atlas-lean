# Mean and variance of a probability density on the real line

A *probability density* on $\mathbb R$ is a measurable function $\rho:\mathbb R\to[0,\infty)$ with $\int_{\mathbb R}\rho(x)\,dx=1$ for Lebesgue measure. It has *finite second moment* when $x\mapsto x^2\rho(x)$ is Lebesgue integrable on $\mathbb R$. For such $\rho$ the functions $x\rho(x)$ and $(x-c)^2\rho(x)$, for every real $c$, are integrable too, and the *mean* and the *variance* of $\rho$ are

$$m_\rho=\int_{\mathbb R}x\,\rho(x)\,dx,\qquad V_\rho=\int_{\mathbb R}(x-m_\rho)^2\rho(x)\,dx.$$

The variance is a finite number $\ge0$.

## Depends on

- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- The bounds $|x|\rho(x)\le(1+x^2)\rho(x)$ and $(x-c)^2\rho(x)\le2(x^2+c^2)\rho(x)$, with integrable right sides (plain text).

## Related topics

- [Variance of a real random variable](../../../../Probability/moments/variances-and-covariances/variance-of-a-real-random-variable.md): $V_\rho$ is the variance of the coordinate function $x\mapsto x$ under the measure with density $\rho$.

## Expansion

- Identify $m_\rho$ and $V_\rho$ with the expectation and the variance of the coordinate function under the measure with density $\rho$.

## Sources

- The definition is the usual one; the finiteness and integrability clauses are derived here.
