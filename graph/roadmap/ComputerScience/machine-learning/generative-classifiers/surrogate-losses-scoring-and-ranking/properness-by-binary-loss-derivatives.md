# Derivative criterion for proper binary probability losses

Let $\ell:\{-1,1\}\times[0,1]\to\mathbb R$ be a binary probability loss whose partial losses $\ell_1$ and $\ell_{-1}$ are differentiable on $[0,1]$, one-sidedly at $0$ and $1$.

Then $\ell$ is proper if and only if there is a weight $w:(0,1)\to[0,\infty)$ such that

$$
-\frac{\ell_1'(t)}{1-t}=\frac{\ell_{-1}'(t)}{t}=w(t)\qquad(0<t<1),
$$

with $\int_\varepsilon^{1-\varepsilon} w(t)\,dt<\infty$ for every $0<\varepsilon<1/2$. The identities are interpreted distributionally on $(0,1)$: the weak derivatives of $\ell_1$ and $\ell_{-1}$ are $-(1-t)w(t)$ and $t w(t)$, respectively. For pointwise formulas the weight is represented by the displayed derivative ratios.

## Depends on

- [Conditional risk of a binary loss](conditional-risk-of-a-binary-loss.md)
- [Proper and strictly proper losses for binary probability estimates](proper-binary-probability-loss.md)
- [Fréchet differentiability at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Fermat's theorem in normed spaces](../../../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- M. D. Reid and R. C. Williamson, [*Composite Binary Losses*](https://jmlr.org/papers/volume11/reid10a/reid10a.pdf), Journal of Machine Learning Research 11 (2010), §3.2, Theorem 1 (Shuford et al.), equation (2), p. 2391.
